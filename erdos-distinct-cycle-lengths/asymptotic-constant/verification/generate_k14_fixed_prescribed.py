"""Realize both fixed prescribed-spectrum rows by exact affine mixtures."""

import argparse
import hashlib
import json
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from zipfile import ZipFile

from generate_k14_tetra_rows import CYCLES, draw_knots, vector
from generate_k14_fixed_affine import SHA256, ENTRY, HERE

SCALE = F(33323, 50000)


def k33_cycles(edges):
    cycles = []
    for count in (4, 6):
        for ids in combinations(range(9), count):
            degree = [0] * 6
            for e in ids:
                u, v = edges[e]
                degree[u] += 1
                degree[v] += 1
            if all(d in (0, 2) for d in degree):
                yield ids, (next(i for i in range(3) if not degree[i]) if count == 4 else 3)


def make(name, spec, weight):
    d = spec["den"]
    if name == "tetra":
        centers = spec["T"] + spec["Z"]
        radii = [spec["b"]] * 4 + spec["bZ"]
        knots, shares = draw_knots(radii)
        vectors = []
        for k in knots:
            vals = [F(t + (1 if i < 4 else -1)*h*k[i]) for i,(t,h) in enumerate(zip(centers,radii))]
            vectors.append([(sum(vals[i] for i in range(4) if e in CYCLES[i]) -
                             next(vals[j] for j in range(4,7) if e not in CYCLES[j]))/2 for e in range(6)])
        edges = list(combinations(range(4),2))
        cycles = list(zip(CYCLES, range(7)))
        n = 4
    else:
        centers = spec["T"] + [spec["G"]]
        radii = [spec["b"]]*3 + [spec["c"]]
        knots, shares = draw_knots(radii[:3]+[2*radii[3]])
        edges = [(i,3+j) for i in range(3) for j in range(3)]
        cycles = list(k33_cycles(edges))
        vectors = []
        for k in knots:
            vals = [F(t + (1 if i<3 else -1)*h*k[i]) for i,(t,h) in enumerate(zip(centers,radii))]
            vectors.append([(vals[3]-vals[u])/2 for u,_ in edges])
        n = 6
    m = len(edges)
    # Fixed coordinates live in length units; the common mixture API uses ticks of 1/320 before scaling.
    ticks = F(320,d)
    version = lambda x: x*ticks
    g = f"{name}Graph"
    rawGraph = "V2K14.graph" if name=="tetra" else vector(f"({u},{v})" for u,v in edges) + "[e]"
    graphDef = f"def {g} : Mesh.Edges {m} {n} := " + (rawGraph if name=="tetra" else "fun e => "+rawGraph)
    fields = [g] + [vector(version(x) for x in v) for v in vectors] + [str(weight*t) for t in shares]
    output = [graphDef, f"def {name} : Row {m} {n} :=\n  ⟨"+",\n    ".join(fields)+"⟩"]
    labels = ["{" + ",".join(map(str,c)) + "}" for c,_ in cycles]
    bands = "["+",\n  ".join(f"({l}, {version(centers[j]-radii[j])}, {version(centers[j]+radii[j])})"
                                  for l,(_,j) in zip(labels,cycles))+"]"
    profit = weight*(2*spec['rank'] - SCALE*F(spec["cost"]))
    cuts = ""
    catalogue = "by decide"
    if name == "k33":
        cuts = r"""private def tree33 : Finset (Fin 9) := {0,1,2,3,6}
private def shore33 := V2MaskGraph.sides (m := 9) (n := 6) [14,16,32,61,0,0,59,0,0]
private def fs33 : List (Fin 9 × ℕ) := [(4,27),(5,45),(7,195),(8,325)]
private theorem k33_tree : isolates k33.graph tree33 shore33 := by unfold isolates; decide +kernel
private theorem k33_basis : ∀ p ∈ fs33, EvenEdges k33.graph (decode 9 p.2) ∧
    decode 9 p.2 \ tree33 = {p.1} := by unfold EvenEdges; decide +kernel
private theorem k33_chords : ∀ e ∉ tree33, e ∈ fs33.map Prod.fst := by decide +kernel

"""
        catalogue = """by
  have h := mask_circuits k33.graph tree33 shore33 k33_tree fs33 k33_basis k33_chords
    (by decide +kernel)
  unfold MaskList at h
  rw [← h]
  decide +kernel"""
    output.append(f"""def {name}Bands : List (Finset (Fin {m}) × ℚ × ℚ) := {bands}

theorem {name}_valid : {name}.valid = true := by decide +kernel
theorem {name}_connected : Mesh.connectedOn {name}.graph univ univ = true := by decide
theorem {name}_band_cert :
    {name}Bands.all (fun s => {name}.cert s.1 s.2.1 s.2.2) = true := by decide +kernel
{cuts}set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem {name}_all_cycles : Mesh.cycles {name}.graph = ({name}Bands.map Prod.fst).toFinset := {catalogue}
theorem {name}_spectrum {{s lo hi}} (h : (s, lo, hi) ∈ {name}Bands) :
    {name}.law.map (lengthOn s) = Mixture.band {name}.mass lo hi :=
  cycle_law _ (List.all_eq_true.mp {name}_band_cert _ h)
theorem {name}_gain :
    2*({m+1-n}:ℝ)*{name}.law.real Set.univ - (∫ x, lengthOn univ x ∂{name}.law) = ({profit}:ℝ) := by
  rw [mass_eq _ {name}_valid,mean_cost _ {name}_valid]
  have gain : (2*{m+1-n}*{name}.mass - (33323/16000000)*{name}.cost : ℚ) = {profit} := by decide +kernel
  unfold tick
  have lifted := congrArg (Rat.cast : ℚ → ℝ) gain
  push_cast at lifted
  exact lifted""")
    return "\n\n".join(output)


def generate(archive):
    with ZipFile(archive) as z:
        raw = z.read(ENTRY)
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError("Unexpected fixed-row source")
    pieces = []
    for mass,kind,spec in json.loads(raw):
        if kind != "dilation" and spec["kind"] in ("tetra_anisotropic","k3m"):
            pieces.append(make("tetra" if spec["kind"]=="tetra_anisotropic" else "k33",spec,F(mass)*SCALE))
    if len(pieces)!=2: raise ValueError("Wrong number of prescribed rows")
    return """module
public import DistinctCycleLengths.V2K14PrescribedRow
public import DistinctCycleLengths.V2MaskCircuits

/-! Fixed rows 207 and 751. Each listed interval is the exact marginal
of its indicated cycle in a common positive metric on K3,3 or K4. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Prescribed
open Finset MetricFamily MeasureTheory V2MaskGraph V2CutCatalogue V2XorCatalogue Mesh.EarCount

"""+"\n\n".join(pieces)+"\n\nend DistinctCycleLengths.V2K14.Prescribed\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = HERE / "V2K14FixedPrescribed.lean"
    body = generate(args.archive)
    if args.check:
        if path.read_text() != body:
            raise SystemExit(f"Generated data mismatch in {path}")
    else:
        path.write_text(body)
