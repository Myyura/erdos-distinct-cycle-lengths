"""Generate the rational Bernstein pieces used for the residual packing in Section 7."""
import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import accumulate
from math import ceil, floor
from pathlib import Path
import json
import sys
import tempfile
from zipfile import ZipFile

HERE = Path(__file__).resolve().parents[1]
OUT = HERE.parent / "lean" / "DistinctCycleLengths"
ARCHIVE = HERE / "inputs" / "packing-certificate.zip"
DIGEST = "5e1a98df2d05ae433db8150a68e04ad32819e843ed70bf8ee92210246bd9be1a"
SCALE = 10**30
CHUNK = 512


def moving_loads(path, moving, cell_count):
    delta = [0] * (cell_count + 1)
    for mass, kind, spec in json.loads(path.read_text()):
        _, _, bands = moving.graph(spec) if kind == "g" else moving.tetr(spec)
        for (a, b), count in bands.items():
            charge = ceil(Fraction(mass) * count * moving.Q / (moving.u * (b-a)))
            delta[a] += charge
            delta[b] -= charge
    return list(accumulate(delta))


def pieces(fixed, moving, *, with_profiles=False):
    variable_load = moving_loads(fixed.BASE / "moving-rows.json", moving, fixed.JFINAL)
    events = defaultdict(lambda: [0, 0, 0])
    for mass, kind, row in json.loads((fixed.BASE / "fixed-rows.json").read_text()):
        _, _, law = fixed.law(kind, row)
        for lo, hi, a, b, c in fixed.rpoly(law):
            for j, coefficient in enumerate((a, b, c)):
                change = ceil(coefficient * Fraction(mass) * fixed.M)
                events[lo][j] += change
                events[hi][j] -= change

    lam = fixed.lam
    points = set(events) | {Fraction(i, 320) for i in range(fixed.JFINAL+1)}
    points.update(Fraction(2*i, 3)/lam for i in range(2, fixed.KSTOP+4)
                  if Fraction(2*i, 3) <= fixed.T)
    points.update([Fraction(4, 3)/lam, Fraction(403, 300)/lam])
    knots = sorted(points)
    a = b = c = 0

    def subdivide(lo, hi, station, load):
        left, right = ceil(lo*lam*SCALE), floor(hi*lam*SCALE)
        if left >= right:
            return
        x, y = Fraction(left, SCALE)/lam, Fraction(right, SCALE)/lam

        def residual(t):
            return 1 - load - (a+t*(b+t*c)) / fixed.M

        first, last = residual(x), residual(y)
        middle = (first+last+c*(y-x)**2/fixed.M)/2
        controls = tuple(floor(SCALE*v) for v in (first, middle, last))
        if min(controls) < 0:
            mid = (lo+hi)/2
            yield from subdivide(lo, mid, station, load)
            yield from subdivide(mid, hi, station, load)
        elif max(controls) > 0:
            certificate_row = (left, right, *controls, station)
            if with_profiles:
                cell = floor(320*lo)
                yield certificate_row, (cell, variable_load[cell], a, b, c)
            else:
                yield certificate_row

    for lo, hi in zip(knots, knots[1:]):
        da, db, dc = events[lo]
        a, b, c = a+da, b+db, c+dc
        station = max(0, floor(3*(lo+hi)*lam/4)-1)
        load = Fraction(variable_load[floor(320*lo)], moving.Q)
        yield from subdivide(lo, hi, station, load)


def contribution(row):
    lo, hi, left, middle, right, j = row
    width = hi-lo
    mass = width*(left+middle+right)
    moment = 4*lo*mass + width**2*(left+2*middle+3*right)
    power = 2**(47-j)
    credit = power*(8*(6+2*j)*mass*SCALE-6*moment)
    demand = 0 if j < 2 else power*24*j*mass*SCALE
    supply = 24*2**47*mass*SCALE if 4*SCALE <= 3*lo and 300*hi <= 403*SCALE else 0
    return credit, demand, supply


def emit(rows, *, check=False):
    imports, chunks, good, sums = [], [], [], []
    total = [0,0,0]
    last = 0
    for offset in range(0, len(rows), CHUNK):
        block = rows[offset:offset+CHUNK]
        index = offset//CHUNK
        name = f"CurrentResidualData{index:02d}"
        imports.append(f"public import DistinctCycleLengths.{name}")
        var = f"rows{index}"
        chunks.append(var)
        good.append(f"valid{index}")
        sums.append(f"sum{index}")
        subtotals = [sum(col) for col in zip(*(contribution(r) for r in block))]
        total = [x+y for x,y in zip(total,subtotals)]
        values = ",\n".join("  ⟨"+",".join(map(str,r))+"⟩" for r in block)
        body = f"""def {var} : List Row := [
{values}]
theorem valid{index} : {var}.all (fun r => decide r.Valid) = true := by decide +kernel
theorem order{index} : orderedCheck {last} {var} {block[-1][1]} = true := by decide +kernel
theorem sum{index} : totals {var} = ⟨{','.join(map(str,subtotals))}⟩ := by decide +kernel"""
        write(name, ["public import DistinctCycleLengths.CurrentResidualArithmetic"], body, check=check)
        last = block[-1][1]
    body = "def certificate : List Row := " + " ++ ".join(chunks)
    body += "\n\ntheorem valid_certificate : certificate.all (fun r => decide r.Valid) = true := by\n"
    body += "  simp only [certificate,List.all_append," + ",".join(good) + "]\n  decide\n"
    body += "\ntheorem certificate_totals : totals certificate = ⟨" + ",".join(map(str,total)) + "⟩ := by\n"
    body += "  simp only [certificate,totals_append," + ",".join(sums) + "]\n  decide +kernel\n"
    body += f"\ntheorem ordered_certificate : orderedCheck 0 certificate {last} = true := by\n  unfold certificate\n"
    for i in reversed(range(1, len(chunks))):
        body += f"  apply ordered_append _ order{i}\n"
    body += "  exact order0\n"
    write("CurrentResidualData", imports, body, check=check)


def write(name, imports, body, *, check):
    text = ("module\n"+"\n".join(imports)+"\n\n@[expose] public section\n"
            "namespace DistinctCycleLengths.CurrentResidual\nset_option maxRecDepth 10000\n\n"
            +body+"\n\nend DistinctCycleLengths.CurrentResidual\n")
    path = OUT / (name + ".lean")
    if check:
        if path.read_text() != text:
            raise SystemExit(f"Residual certificate differs: {name}")
    else:
        path.write_text(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare generated pieces with the Lean sources.")
    args = parser.parse_args()
    if sha256(ARCHIVE.read_bytes()).hexdigest() != DIGEST:
        raise SystemExit("Unexpected packing archive")
    with tempfile.TemporaryDirectory() as tmp:
        with ZipFile(ARCHIVE) as archive:
            archive.extractall(tmp)
        sys.path.insert(0, str(Path(tmp) / "packing-certificate"))
        import fixed
        import moving
        emit(list(pieces(fixed, moving)), check=args.check)
