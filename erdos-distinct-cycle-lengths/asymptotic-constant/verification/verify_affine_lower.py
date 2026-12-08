"""Recompute the four-decimal lower endpoint using only the affine fixed laws."""

from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from math import ceil, floor
from pathlib import Path
import sys
import tempfile
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parent / "generators"))
from generate_residual_packing import ARCHIVE, DIGEST, SCALE, contribution, moving_loads

LOWER = Fraction("1.575202464375549")


def affine_profile(fixed):
    changes = defaultdict(int)
    profit = Fraction(0)
    count = 0
    for amount, kind, graph in json.loads((fixed.BASE / "fixed-rows.json").read_text()):
        if kind != "dilation" and graph["kind"] != "affine":
            continue
        mass = Fraction(amount)
        rank, cost, law = fixed.law(kind, graph)
        profit += fixed.lam * mass * (2 * rank - fixed.lam * cost)
        count += 1
        for left, right, value, linear, quadratic in fixed.rpoly(law):
            if linear or quadratic or value < 0:
                raise ValueError("The selected source law has a nonconstant band.")
            height = ceil(value * mass * fixed.M)
            changes[left] += height
            changes[right] -= height
    return count, profit, changes


def moving_profit(directory, moving):
    profit = Fraction(0)
    count = 0
    for amount, kind, graph in json.loads((directory / "moving-rows.json").read_text()):
        rank, cost, _ = moving.graph(graph) if kind == "g" else moving.tetr(graph)
        profit += Fraction(amount) * (2 * rank - cost)
        count += 1
    return count, profit


def verify(directory):
    sys.path.insert(0, str(directory))
    import fixed
    import moving

    nf, fixed_profit, changes = affine_profile(fixed)
    nm, graph_profit = moving_profit(directory, moving)
    if (nf, nm) != (896, 3150):
        raise ValueError("Unexpected number of graph laws.")
    loads = moving_loads(directory / "moving-rows.json", moving, fixed.JFINAL)
    knots = {x * fixed.lam for x in changes}
    knots.update(i * moving.u for i in range(fixed.JFINAL + 1))
    knots.update(Fraction(2 * i, 3) for i in range(3, 50) if Fraction(2 * i, 3) <= fixed.T)
    knots.update((Fraction(4, 3), Fraction(403, 300)))
    knots = sorted(knots)
    credit = demand = supply = count = active = 0
    peak = Fraction(0)
    for a, b in zip(knots, knots[1:]):
        active += changes.get(a / fixed.lam, 0)
        charge = Fraction(active, fixed.M) + Fraction(loads[floor(a / moving.u)], moving.Q)
        if not 0 <= charge <= 1:
            raise ValueError(f"Invalid occupied density on [{a}, {b}].")
        peak = max(peak, charge)
        # Round the residual height and its supporting interval inward.
        height = floor((1 - charge) * SCALE)
        lo, hi = ceil(a * SCALE), floor(b * SCALE)
        if height and lo < hi:
            stations = max(0, floor(3 * (a + b) / 4) - 1)
            c, d, s = contribution((lo, hi, height, height, height, stations))
            credit += c
            demand += d
            supply += s
            count += 1
    if active + changes.get(knots[-1] / fixed.lam, 0) != 0 or demand > supply:
        raise ValueError("The residual balance or the long-chain allocation failed.")
    denominator = 72 * 2**47 * SCALE**3
    profit = fixed_profit + graph_profit + Fraction(credit, denominator)
    if profit <= LOWER**2:
        raise ValueError("The packing misses the stated strict threshold.")
    print(f"Affine and dilational fixed laws: {nf}; moving laws: {nm}.")
    print(f"Constant residual intervals: {count}; peak occupied upper density: {peak}.")
    print(f"Long demand: {Fraction(demand, denominator)}; reservoir supply: {Fraction(supply, denominator)}.")
    print(f"Packing profit: {profit}.")
    print(f"Strict lower bound on C: {LOWER}.")


if __name__ == "__main__":
    if not __debug__ or sha256(ARCHIVE.read_bytes()).hexdigest() != DIGEST:
        raise SystemExit("Use the pinned packing archive and Python without -O.")
    with tempfile.TemporaryDirectory() as tmp, ZipFile(ARCHIVE) as bundle:
        bundle.extractall(tmp)
        verify(Path(tmp) / "packing-certificate")
