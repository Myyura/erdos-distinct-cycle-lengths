"""Generate the 34 centered spherical rows from the fixed K14 packing data."""

import argparse
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from generate_k14_fixed_affine import ENTRY, SHA256, HERE, encode, lean_list, tree_layout


def generate(archive, product=False):
    with ZipFile(archive) as z:
        raw = z.read(ENTRY)
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError("Unexpected fixed-row input")
    dimensions = {"box3_edges": 3, "product_sphere2_edges": 6} if product else {"sphere_edges": 3, "sphere5_edges": 5}
    result = []
    total = Fraction(0)
    for i, (w, kind, spec) in enumerate(json.loads(raw)):
        if kind == "dilation" or spec["kind"] not in dimensions:
            continue
        d = dimensions[spec["kind"]]
        coords = [[Fraction(x) for x in e[2:]] for e in spec["edges"]]
        if not all(len(p) == d+1 for p in coords):
            raise ValueError(f"Dimension mismatch at fixed row {i}")
        den = math.lcm(*(x.denominator for p in coords for x in p))
        edges = [(e[0],e[1],p[0],p[0]) for e,p in zip(spec["edges"],coords)]
        base, gain = encode(i,Fraction(w),spec["vertices"],edges,den)
        tree, other, _ = tree_layout(spec["vertices"],edges)
        order = [edge for edge,_ in tree] + other
        vectors = [lean_list(str(int(x*den)) for x in coords[j][1:]) for j in order]
        total += gain
        chart = (".cube" if d == 3 else ".spherePair") if product else str(d)
        result.append(f"  ⟨{base.strip()}, {chart},\n    {lean_list(vectors)}⟩")
    count = 6 if product else 34
    if len(result) != count:
        raise ValueError("Wrong number of fixed rows")
    name = "product" if product else "sphere"
    row_type = f"{name.capitalize()}Row"
    note = ("The five independent-coordinate boxes and one product of spheres." if product else
            "The 18 five-dimensional and 16 three-dimensional isotropic fixed\ncharts.")
    rows = "\n".join(f"def {name}Row{i:02} : {row_type} :=\n{row}" for i, row in enumerate(result))
    names = lean_list(f"{name}Row{i:02}" for i in range(count))
    return f"""module
public import DistinctCycleLengths.V2K14{row_type}

/-! {note} Each vector uses the same denominator as its edge center. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed

{rows}

def {name}Rows : List {row_type} := {names}

theorem {name}_count : {name}Rows.length = {count} := by decide
theorem {name}_valid : {name}Rows.all {row_type}.valid = true := by decide +kernel
theorem {name}_admissible : ({name}Family {name}Rows).Admissible := {name}Family_admissible _ {name}_valid

theorem {name}_profit :
    2*({name}Family {name}Rows).integratedRank - ({name}Family {name}Rows).integratedCost = ({total} : ℝ) := by
  rw [{name}Family_gain _ {name}_valid]
  have h : ({name}Rows.map (fun r => r.base.gain)).sum = ({total} : ℚ) := by decide +kernel
  rw [h]
  norm_num

end DistinctCycleLengths.V2K14Fixed
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--product", action="store_true", help="Generate the 5 boxes and one product of spheres.")
    args = parser.parse_args()
    path = HERE / ("V2K14FixedProducts.lean" if args.product else "V2K14FixedSpheres.lean")
    body = generate(args.archive, args.product)
    if args.check:
        if path.read_text() != body:
            raise SystemExit(f"Generated data mismatch in {path}")
    else:
        path.write_text(body)
