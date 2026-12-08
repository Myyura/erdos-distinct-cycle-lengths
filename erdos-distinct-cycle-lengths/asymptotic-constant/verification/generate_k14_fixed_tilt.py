"""Reconstruct the nonzero-tilt spherical metric and its corrected total cost."""

import argparse
import hashlib
import json
import math
from fractions import Fraction as F
from pathlib import Path
from zipfile import ZipFile

from generate_k14_fixed_affine import SHA256, ENTRY, HERE, SCALE, encode, tree_layout, lean_list


def generate(archive):
    with ZipFile(archive) as z:
        raw = z.read(ENTRY)
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError("Unexpected fixed-row input")
    [(i, mass, spec)] = [(i,F(w),s) for i,(w,k,s) in enumerate(json.loads(raw))
                         if k != "dilation" and s["kind"] == "tilted_sphere2_edges"]
    rows = [tuple(map(F,e[2:])) for e in spec["edges"]]
    b = list(map(F,spec["tilt"]))
    den = math.lcm(*(x.denominator for row in rows for x in row))
    costs = [c + sum(x*y for x,y in zip(v,b))/3 for c,*v in rows]
    if sum(costs) != F(spec["cost"]):
        raise ValueError("Incorrect tilted cost")
    edges = [(u,v,p[0],p[0]) for (u,v,*_),p in zip(spec["edges"],rows)]
    base,_ = encode(i,mass,spec["vertices"],edges,den)
    tree,other,_ = tree_layout(spec["vertices"],edges)
    order = [j for j,_ in tree]+other
    shifts = lean_list(lean_list(str(int(x*den)) for x in rows[j][1:]) for j in order)
    raw_mass = mass
    mass *= SCALE
    center = sum(costs)*den
    gain = mass*(2*spec["rank"]-SCALE*sum(costs))
    return f"""module
public import DistinctCycleLengths.V2K14Tilted

/-! Fixed row {i}, including the covariance correction to its mean cost. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open MeasureTheory Finset MetricFamily

def tiltedRow : TiltedRow :=
  ⟨{base.strip()},
    {shifts},
    #v[{', '.join(map(str,b))}]⟩

theorem tilted_valid : tiltedRow.valid = true := by decide +kernel
theorem tilted_rawCost : tiltedRow.rawCost = {center} := by decide +kernel

theorem tilted_gain :
    2*({spec['rank']}:ℝ)*tiltedRow.law.real Set.univ - (∫ x, lengthOn univ x ∂tiltedRow.law) = ({gain}:ℝ) := by
  rw [tiltedRow.mass_eq tilted_valid,tiltedRow.mean_cost tilted_valid,tilted_rawCost]
  have wt : tiltedRow.base.weight = ({mass}:ℝ) := by
    change (33323/50000 : ℝ)*{raw_mass.numerator}/{raw_mass.denominator} = _
    norm_num
  have factor : tiltedRow.sphere.factor = ({SCALE/den}:ℝ) := by
    change (33323/50000 : ℝ)/{den} = _
    norm_num
  rw [wt,factor]
  norm_num

end DistinctCycleLengths.V2K14Fixed
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = HERE / "V2K14FixedTilt.lean"
    body = generate(args.archive)
    if args.check:
        if path.read_text() != body:
            raise SystemExit(f"Generated data mismatch in {path}")
    else:
        path.write_text(body)
