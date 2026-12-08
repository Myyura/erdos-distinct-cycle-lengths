"""Generate binary circulation certificates excluding zero spherical radii."""
import argparse
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from generate_k14_fixed_affine import ENTRY, HERE, SHA256, tree_layout


def graph_rows(archive):
    with ZipFile(archive) as bundle:
        raw = bundle.read(ENTRY)
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError("Unexpected fixed-row input")
    for idx, (_, kind, spec) in enumerate(json.loads(raw)):
        if kind == "dilation" or spec["kind"] not in {"sphere_edges", "sphere5_edges"}:
            continue
        entries = [[Fraction(x) for x in e[2:]] for e in spec["edges"]]
        den = math.lcm(*(a.denominator for row in entries for a in row))
        edges = [(e[0], e[1], row[0], row[0]) for e, row in zip(spec["edges"], entries)]
        tree, other, labels = tree_layout(spec["vertices"], edges)
        order = [i for i, _ in tree] + other
        vectors = [tuple(int(a*den) for a in entries[i][1:]) for i in order]
        layout = [(p, j+1) for j, (_, p) in enumerate(tree)]
        layout.extend((labels[edges[j][0]], labels[edges[j][1]]) for j in other)
        yield layout, vectors, idx, spec["envelope_den"]


def basis(layout):
    branches = max(max(e) for e in layout)
    shores = [1 << (j+1) for j in range(branches)]
    for j in reversed(range(branches)):
        p = layout[j][0]
        if p:
            shores[p-1] |= shores[j]
    generators = []
    for j, (u, v) in enumerate(layout[branches:], branches):
        mask = 1 << j
        for e, shore in enumerate(shores):
            if ((shore >> u) ^ (shore >> v)) & 1:
                mask |= 1 << e
        generators.append((j, mask))
    return shores, generators


def certificate(i, layout, vectors):
    row = f"sphereRow{i:02d}"
    end = f"∀ C ∈ Mesh.cycles {row}.base.graph, 0 < {row}.shiftSquare C"
    if all(x[0] > 0 for x in vectors):
        return f"""theorem positive{i:02d} : {end} :=
  {row}.positive_hash 0 (by decide +kernel)
"""
    weights = [sum(3**j * a for j, a in enumerate(row)) for row in vectors]
    if all(w > 0 for w in weights):
        return f"""theorem positive{i:02d} : {end} :=
  {row}.positive_hash 3 (by decide +kernel)
"""
    shores, generators = basis(layout)
    pairs = "[" + ", ".join(f"(⟨{e}, by decide⟩, {w})" for e, w in generators) + "]"
    masks = [f for _, f in generators]
    span = [0]
    for g in masks:
        span += [w ^ g for w in span]
    for k in (1, 3, 5, 7, 31, 257):
        weights = [sum(k**j * a for j, a in enumerate(row)) for row in vectors]
        if all(sum(w for e, w in enumerate(weights) if (word >> e) & 1) for word in span[1:]):
            break
    else:
        raise ValueError(f"No scalar separates the nonzero circulations at chart {i}")
    split = len(generators)-6
    evaluate = ("by decide +kernel" if split <= 0 else
                f"by\n  iterate {split} all_goals apply visit_cons\n  all_goals decide +kernel")
    return f"""private def basis{i:02d} : List (Fin {row}.base.edges × ℕ) := {pairs}
private def weights{i:02d} : List ℤ := {weights}
private theorem topology{i:02d} : basisOK {row} {shores} basis{i:02d} := by decide +kernel
private theorem shifts{i:02d} : List.ofFn ({row}.hashCoord {k}) = weights{i:02d} := by decide +kernel
private theorem words{i:02d} : visitWords weights{i:02d} {masks} 0 = true := {evaluate}

theorem positive{i:02d} : {end} :=
  {row}.checked_shift_pos {k} _ basis{i:02d} topology{i:02d} weights{i:02d} shifts{i:02d} words{i:02d}
"""


def generate(archive):
    rows = list(graph_rows(archive))
    if len(rows) != 34:
        raise ValueError("Expected 34 fixed spherical charts")
    cuts = (0, 10, 20, 21, 22, 24, 25, 26, 34)
    for lo, hi in zip(cuts, cuts[1:]):
        yield f"V2K14SphereNonzero{lo:02d}", """module
public import DistinctCycleLengths.V2K14SphereCirculation

/-! Nonzero shift resultants for the indicated fixed spherical charts.
The graph, edge shifts and chord-space traversal are checked in Lean. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.SphereRow.Data
open V2K14Fixed
set_option maxRecDepth 20000
set_option maxHeartbeats 0

""" + "\n".join(certificate(i, *rows[i][:2]) for i in range(lo, hi)) + """
end DistinctCycleLengths.V2K14Fixed.SphereRow.Data
"""

    groups = {}
    for _, _, idx, denominator in rows:
        groups.setdefault(denominator, []).append(idx)
    cases = "\n".join("  | "+" | ".join(map(str, indices))+" => "+str(den)
                      for den, indices in sorted(groups.items()))
    yield "V2K14SphereGrid", """module
public import DistinctCycleLengths.V2K14FixedSpheres

/-! Native rational grid denominators of the fixed spherical input rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.SphereRow

def ledgerDenominator (r : SphereRow) : ℕ :=
  match r.base.sourceIndex with
""" + cases + """
  | _ => 0

def ledgerPrecision (r : SphereRow) : ℕ := r.ledgerDenominator / r.base.edgeDen

theorem ledger_denominators : sphereRows.all (fun r => decide
    (0 < r.ledgerPrecision ∧ r.ledgerPrecision * r.base.edgeDen = r.ledgerDenominator)) := by decide +kernel

end DistinctCycleLengths.V2K14Fixed.SphereRow
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, text in generate(args.archive):
        p = HERE / (name+".lean")
        if args.check:
            if p.read_text() != text:
                raise SystemExit(f"Generated data mismatch in {p}")
        else:
            p.write_text(text)
