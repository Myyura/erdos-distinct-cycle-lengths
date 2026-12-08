"""Cross-check the original fixed-row DFS by counting binary cycle-space words.

By default this verifies the 305 fixed affine graphs on more than 21 edges
and of rank at most 17. Use --all for all 896 affine and dilation rows.
No generated Lean table or cached DFS output is used.
"""

import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import json
from math import lcm
from pathlib import Path
import sys
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parent / "generators"))
from generate_k14_fixed_affine import ENTRY, tree_layout
from generate_k14_large_affine import basis
from generate_residual_packing import ARCHIVE, DIGEST


@lru_cache(maxsize=4)
def cycle_columns(edges):
    last, _, generators = basis(edges)
    rank = len(generators)
    cap = (1 << (1 << rank)) - 1
    # Bit j in a column represents word j of the fundamental cycle space.
    waves = []
    for i in range(rank):
        half = 1 << i
        waves.append((cap // ((1 << half) + 1)) << half)
    cols = []
    incident = [[] for _ in range(last + 1)]
    for i, (u, v) in enumerate(edges):
        col = 0
        for wave, (_, generator) in zip(waves, reversed(generators)):
            if generator >> i & 1:
                col ^= wave
        cols.append(col)
        incident[u].append(col)
        incident[v].append(col)
    # A nonempty connected support is one circle exactly when every
    # occupied vertex has degree two. Each fundamental word is even.
    nonempty = forbidden = 0
    shore = []
    for ends in incident:
        one = two = three = 0
        for col in ends:
            three |= two & col
            two |= one & col
            one |= col
        forbidden |= three
        shore.append(one & ~nonempty)
        nonempty |= one
    while True:
        before = shore.copy()
        for (u, v), col in zip(edges, cols):
            part = (shore[u] | shore[v]) & col
            shore[u] |= part
            shore[v] |= part
        if shore == before:
            break
    split = 0
    for (u, _), col in zip(edges, cols):
        split |= col & ~shore[u]
    connected = nonempty & ~split
    return cols, connected & ~forbidden, (connected & forbidden).bit_count()


def endpoint_histogram(cols, selected, weights):
    width = max(sum(p[i] for p in weights) for i in (0, 1)).bit_length()
    base = 1 << width
    digits = [0] * (2 * width)
    for col, (a, b) in zip(cols, weights, strict=True):
        v = a + base * b
        carry = 0
        for i, digit in enumerate(digits):
            add = col if v >> i & 1 else 0
            digits[i] = digit ^ add ^ carry
            carry = (digit & add) | (digit & carry) | (add & carry)
        if carry:
            raise ValueError("Endpoint code overflows its radix")
    hist = Counter()
    def visit(i, live, code):
        if not live:
            return
        if i < 0:
            a, b = code % base, code // base
            hist[min(a, b), max(a, b)] += live.bit_count()
            return
        visit(i-1, live & ~digits[i], code)
        visit(i-1, live & digits[i], code | (1 << i))
    visit(len(digits)-1, selected, 0)
    return hist


def run(whole):
    if sha256(ARCHIVE.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("Packing archive digest differs from the manuscript certificate")
    src = Path(__file__).resolve().parent / "certificates" / "packing"
    with ZipFile(ARCHIVE) as z:
        rows = json.loads(z.read(ENTRY))
        for name in ("fixed.py", "profiles.py"):
            if (src / name).read_bytes() != z.read("packing-certificate/" + name):
                raise ValueError(f"The original verifier differs from its archive: {name}")
    sys.path.insert(0, str(src))
    from fixed import count, law
    total = groups = checks = 0
    graphs = set()
    exceptional = {}
    receipt = sha256()
    for source, (_, kind, r) in enumerate(rows):
        if kind == "dilation":
            n, pairs, a, b = r
            edges = [(u, v, Fraction(a), Fraction(b)) for u, v in pairs]
        elif r["kind"] == "affine":
            n = r["vertices"]
            edges = [(u, v, Fraction(a), Fraction(b)) for u, v, a, b in r["edges"]]
        else:
            continue
        if not whole and (len(edges) <= 21 or len(edges)-n+1 > 17):
            continue
        tree, other, verts = tree_layout(n, edges)
        order = [i for i, _ in tree] + other
        graph = tuple((p,j+1) for j,(_,p) in enumerate(tree)) + tuple(
            (verts[edges[j][0]], verts[edges[j][1]]) for j in other)
        den = lcm(*(q.denominator for edge in edges for q in edge[2:]))
        integer = [(u,v,int(a*den),int(b*den)) for u,v,a,b in edges]
        cols, selected, excess = cycle_columns(graph)
        groups_by_pair = endpoint_histogram(cols, selected, [integer[i][2:] for i in order])
        original, _ = count(n, integer)
        if original != groups_by_pair:
            raise ValueError(f"Endpoint multiplicities differ on source row {source}")
        # The original affine source first counts edge-type vectors. Compare
        # its actual density jumps too, including its optional per-cycle ceiling.
        jumps = Counter()
        q = None if kind == "dilation" else r.get("density_ceiling_denominator")
        for (a,b), copies in groups_by_pair.items():
            height = Fraction(den, b-a)
            if q is not None:
                value = height * q
                height = Fraction(-(-value.numerator // value.denominator), q)
            jumps[Fraction(a,den)] += copies * height
            jumps[Fraction(b,den)] -= copies * height
        _, _, source_law = law(kind, r)
        native = {}
        for x, coef in source_law.items():
            if isinstance(coef, (list, tuple)):
                if any(coef[1:]):
                    raise ValueError(f"Nonconstant affine source density in row {source}")
                coef = coef[0]
            if coef:
                native[x] = coef
        if {x:y for x,y in jumps.items() if y} != native:
            raise ValueError(f"Reconstructed source density differs in row {source}")
        count_roles = sum(original.values())
        if excess:
            exceptional[str(source)] = {"discarded_connected_words":excess, "endpoint_groups":len(original),
                                   "labelled_cycles":count_roles}
        checks += 1
        total += count_roles
        groups += len(original)
        graphs.add(graph)
        for (a,b),copies in sorted(original.items()):
            receipt.update(f"{source} {a} {b} {copies}\n".encode("ascii"))
    expected = 896 if whole else 305
    if checks != expected:
        raise ValueError(f"Expected {expected} source rows but found {checks}")
    report = {
        "rows": checks, "topologies": len(graphs), "endpoint_groups": groups,
        "labelled_cycles": total, "sha256_of_canonical_counts": receipt.hexdigest(),
        "connected_noncycle_corrections": exceptional,
    }
    filename = Path(__file__).resolve().parent / "certificates" / "fixed-affine-histograms.json"
    key = "all_fixed_affine_and_dilation" if whole else "large_fixed_through_rank_17"
    if report != json.loads(filename.read_text())[key]:
        raise ValueError("Canonical counts differ from the published receipt")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="check all 896 fixed affine/dilation rows")
    run(parser.parse_args().all)
