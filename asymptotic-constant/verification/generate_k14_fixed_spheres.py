"""Generate the 34 centered spherical rows from the fixed K14 packing data."""

import argparse
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from generate_k14_fixed_affine import ENTRY, SHA256, HERE, encode, lean_list, tree_layout


def generate(archive):
    with ZipFile(archive) as z:
        raw = z.read(ENTRY)
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError("Unexpected fixed-row input")
    result = []
    total = Fraction(0)
    for i, (w, kind, spec) in enumerate(json.loads(raw)):
        if kind == "dilation" or spec["kind"] not in ("sphere_edges","sphere5_edges"):
            continue
        d = 3 if spec["kind"] == "sphere_edges" else 5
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
        result.append(f"  ⟨{base.strip()}, {d},\n    {lean_list(vectors)}⟩")
    if len(result) != 34:
        raise ValueError("Wrong number of fixed spherical rows")
    return """module
public import DistinctCycleLengths.V2K14SphereRow

/-! The 18 five-dimensional and 16 three-dimensional isotropic fixed
charts. Each vector uses the same denominator as its edge center. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed

""" + "\n".join(f"def sphereRow{i:02} : SphereRow :=\n" + row for i,row in enumerate(result)) + (
        "\n\ndef sphereRows : List SphereRow := " + lean_list(f"sphereRow{i:02}" for i in range(len(result)))
    ) + f"""

theorem sphere_count : sphereRows.length = 34 := by decide
theorem sphere_valid : sphereRows.all SphereRow.valid = true := by decide +kernel
theorem sphere_admissible : (sphereFamily sphereRows).Admissible := sphereFamily_admissible _ sphere_valid

theorem sphere_profit :
    2*(sphereFamily sphereRows).integratedRank - (sphereFamily sphereRows).integratedCost = ({total} : ℝ) := by
  rw [sphereFamily_gain _ sphere_valid]
  have h : (sphereRows.map (fun r => r.base.gain)).sum = ({total} : ℚ) := by decide +kernel
  rw [h]
  norm_num

end DistinctCycleLengths.V2K14Fixed
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = HERE / "V2K14FixedSpheres.lean"
    body = generate(args.archive)
    if args.check:
        if path.read_text() != body:
            raise SystemExit(f"Generated data mismatch in {path}")
    else:
        path.write_text(body)
