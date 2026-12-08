"""Generate common attainable slope/intercept pairs for the diagonal catalogue.

At each candidate slope the two possible witnesses are a mixture of archived
two-state atoms and a single entropy label. Decimal logarithms propose a height
for the latter. The emitted Lean proof certifies it using rational logarithm
bounds. Removing a point below the chord between its neighbours is sound by
convex interpolation of the witnesses for those neighbours.
"""
from bisect import bisect_left
from decimal import Decimal, localcontext
from fractions import Fraction as F
from pathlib import Path
import argparse
import gzip
import json
from math import lcm

from generate_c8_diagonal_rows import blend, hull
from generate_c8_diagrams import HERE
from generate_c8_kernels import rep

SCALE = 10**10
OUT = HERE.parent / "lean/DistinctCycleLengths"
NS = "DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar"


def module(out, name, imports, body):
    out.joinpath(f"{name}.lean").write_text(
        "module\n" + "".join(f"public import DistinctCycleLengths.{i}\n" for i in imports)
        + "\n/-! Generated rational certificates for the diagonal C8 catalogue. -/\n"
        + "@[expose] public section\nnamespace " + NS + "\nnoncomputable section\n"
        + body + "\nend\nend " + NS + "\n"
    )


def grid():
    directory = HERE / "inputs"
    atoms = [tuple(map(F, p)) for p in json.loads(gzip.decompress(
        (directory / "c8-explicit.json.gz").read_bytes()))["atoms"]]
    mu = F(json.loads((directory / "two-state-parameters.json").read_text())["z"][10])
    chain = hull(atoms, mu)
    xs = [p[0] for p in chain]
    knots = {F(round(x*SCALE), SCALE) for x in xs if x <= F(1,2)}
    knots |= {F(i, 3 * 2**j) for j in range(1,30) for i in (3,4,5) if 2*i <= 3*2**j}
    knots |= {F(0), F(1,2)}
    result = []
    for w in sorted(knots):
        if not w:
            point = w, 0, "real_zero", "fun _ => (0,0)"
        else:
            j = max(1, bisect_left(xs, w))
            a, b = chain[j-1], chain[j]
            t = (b[0]-w)/(b[0]-a[0])
            val = blend(t, a[3], b[3])
            linear = mu*val[1] + (1-mu)*val[3]
            with localcontext() as ctx:
                ctx.prec = 75
                v = Decimal(w.numerator)/w.denominator
                entropy = v*(Decimal(1557)/1699*(Decimal(8)/3-Decimal(1699)/2000)
                             -Decimal(1557)/2000*v.ln()/Decimal(2).ln())
                ent_units = int(entropy*SCALE)-1
            linear_units = int(linear*SCALE)
            if linear_units >= ent_units:
                recipe = f"(.blend {rep(t)} {a[2]} {b[2]} : MixCode)"
                proof = f"{recipe}.sound lookup lookup_valid (by decide +kernel)"
                pair = f"pairOf ({recipe}.value lookup)"
                point = w, linear_units, proof, pair
            else:
                h = F(ent_units, SCALE)
                shift = 0
                while 2**shift*w < 1:
                    shift += 1
                proof = f"entropy_test_sound (shift := {shift}) (by decide +kernel)"
                point = w, ent_units, proof, f"fun _ => ({rep(w)},{rep(h)})"
        while len(result)>=2:
            (x,h,*_), (y,k,*_) = result[-2:]
            if (k-h)*(w-y) > (point[1]-k)*(y-x):
                break
            result.pop()
        result.append(point)
    return result


def generate(out, points, group=8):
    out.mkdir(exist_ok=True, parents=True)
    n = len(points)
    xd = lcm(*(w.denominator for w,_,_,_ in points))
    raw = "module\npublic import Init.Data.Vector.Basic\n\n@[expose] public section\n"
    raw += "namespace DistinctCycleLengths.V2C8Raw\n"
    raw += f"def xScale : Nat := {xd}\ndef hScale : Nat := {SCALE}\n"
    raw += f"def knots : Vector (Nat × Nat) {n} := #v[\n"
    raw += ",\n".join(f"  ({int(w*xd)}, {h})" for w,h,_,_ in points)
    raw += "]\n"
    fixed = [int(w*xd)+(h<<56) for w,h,_,_ in points]
    assert all(int(w*xd)<2**56 and 0<=h<2**40 for w,h,_,_ in points)
    value = sum(v<<(96*i) for i,v in enumerate(fixed))
    raw += f"def packedKnots : Nat := {value}\n"
    raw += "def knotAt (i : Nat) : Nat × Nat :=\n"
    raw += "  let x := packedKnots >>> (96*i)\n"
    raw += "  (x &&& 72057594037927935, (x >>> 56) &&& 1099511627775)\n"
    raw += "end DistinctCycleLengths.V2C8Raw\n"
    out.joinpath("V2C8RawKnots.lean").write_text(raw)
    packed = "def knots : Vector Knot " + str(n) + " := #v[\n"
    packed += ",\n".join("  ⟨"+rep(w)+","+rep(F(h,SCALE))+"⟩" for w,h,_,_ in points)
    packed += "]\n\n"
    module(out,"V2DiagonalKnotData",["V2DiagonalScalar"],packed)
    names = []
    for start in range(0,n,group):
        name = f"V2DiagonalKnotProof{start//group:02d}"
        names.append(name)
        body = ""
        uses_lookup = False
        for j in range(start,min(n,start+group)):
            w, h, proof, pair = points[j]
            uses_lookup |= "lookup" in proof
            body += f"theorem knot{j} : Attains knots[{j}].w knots[{j}].h := by\n"
            body += f"  change Attains {rep(w)} {rep(F(h,SCALE))}\n"
            body += f"  apply fromPair (q := {pair}) ({proof})\n"
            body += "  · decide +kernel\n  · decide +kernel\n\n"
        deps = ["V2DiagonalKnotData"]+ (["V2AtomPalette"] if uses_lookup else [])
        module(out,name,deps,body)
    body = f"theorem allKnots (i : Fin {n}) : Attains knots[i].w knots[i].h := by\n  fin_cases i\n"
    body += "".join(f"  · exact knot{j}\n" for j in range(n))
    module(out,"V2DiagonalKnots",names,body)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out",type=Path,default=OUT)
    args=cli.parse_args()
    generate(args.out,grid())
