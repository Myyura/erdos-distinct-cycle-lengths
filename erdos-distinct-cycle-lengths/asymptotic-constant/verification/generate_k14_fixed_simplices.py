"""Generate the 30 simplex laws from the fixed K14 packing data."""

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
    dimensions = {"simplex_edges": 2, "simplex3_edges": 3, "simplex5_edges": 5}
    for i, (w, kind, spec) in enumerate(json.loads(raw)):
        if kind == "dilation" or spec["kind"] not in dimensions:
            continue
        dim = dimensions[spec["kind"]]
        coords = [[Fraction(x) for x in edge[2:]] for edge in spec["edges"]]
        if not all(len(p) == dim + 1 for p in coords):
            raise ValueError(f"Dimension mismatch at fixed row {i}")
        den = math.lcm(*(x.denominator for p in coords for x in p))
        means = [sum(p) / (dim + 1) for p in coords]
        edges = [(e[0], e[1], m, m) for e, m in zip(spec["edges"], means)]
        base, gain = encode(i, Fraction(w), spec["vertices"], edges, den * (dim + 1))
        tree, other, _ = tree_layout(spec["vertices"], edges)
        order = [edge for edge, _ in tree] + other
        corners = [lean_list(str(int(x * den)) for x in coords[j]) for j in order]
        result.append(f"  ⟨{base.strip()}, {dim},\n    {lean_list(corners)}⟩")
        total += gain
    if len(result) != 30:
        raise ValueError("Wrong number of fixed simplex rows")
    header = """module
public import DistinctCycleLengths.V2K14SimplexRow

/-! The nine triangle, eighteen tetrahedron and three five-simplex rows
in the K14 fixed layer, with one common barycentric parameter per graph. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed

"""
    rows = "\n".join(f"def simplexRow{i:02} : SimplexRow :=\n{row}" for i, row in enumerate(result))
    names = lean_list(f"simplexRow{i:02}" for i in range(len(result)))
    return header + rows + f"""

def simplexRows : List SimplexRow := {names}

theorem simplex_count : simplexRows.length = 30 := by decide
theorem simplex_valid : simplexRows.all SimplexRow.valid = true := by decide +kernel
theorem simplex_admissible : (simplexFamily simplexRows).Admissible :=
  simplexFamily_admissible _ simplex_valid

theorem simplex_profit :
    2*(simplexFamily simplexRows).integratedRank - (simplexFamily simplexRows).integratedCost = ({total} : ℝ) := by
  rw [simplexFamily_gain _ simplex_valid]
  have h : (simplexRows.map (fun r => r.base.gain)).sum = ({total} : ℚ) := by decide +kernel
  rw [h]
  norm_num

end DistinctCycleLengths.V2K14Fixed
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = HERE / "V2K14FixedSimplices.lean"
    body = generate(args.archive)
    if args.check:
        if path.read_text() != body:
            raise SystemExit(f"Generated data mismatch in {path}")
    else:
        path.write_text(body)
