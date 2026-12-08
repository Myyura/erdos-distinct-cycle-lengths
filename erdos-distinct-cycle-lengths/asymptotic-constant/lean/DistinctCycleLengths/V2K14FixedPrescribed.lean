module
public import DistinctCycleLengths.V2K14PrescribedRow
public import DistinctCycleLengths.V2MaskCircuits

/-! Fixed rows 207 and 751. Each listed interval is the exact marginal
of its indicated cycle in a common positive metric on K3,3 or K4. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Prescribed
open Finset MetricFamily MeasureTheory V2MaskGraph V2CutCatalogue V2XorCatalogue Mesh.EarCount

def k33Graph : Mesh.Edges 9 6 := fun e => #v[(0,3), (0,4), (0,5), (1,3), (1,4), (1,5), (2,3), (2,4), (2,5)][e]

def k33 : Row 9 6 :=
  ⟨k33Graph,
    #v[318, 318, 318, 316, 316, 316, 314, 314, 314],
    #v[317, 317, 317, 315, 315, 315, 319, 319, 319],
    #v[319, 319, 319, 317, 317, 317, 316, 316, 316],
    90709548727995448599240237669/1750000000000000000000000000000000,
    30236516242665149533080079223/1750000000000000000000000000000000,
    90709548727995448599240237669/1750000000000000000000000000000000⟩

def k33Bands : List (Finset (Fin 9) × ℚ × ℚ) := [({0,1,3,4}, 1264, 1272),
  ({0,1,6,7}, 1264, 1272),
  ({0,2,3,5}, 1264, 1272),
  ({0,2,6,8}, 1264, 1272),
  ({1,2,4,5}, 1264, 1272),
  ({1,2,7,8}, 1264, 1272),
  ({3,4,6,7}, 1260, 1268),
  ({3,5,6,8}, 1260, 1268),
  ({4,5,7,8}, 1260, 1268),
  ({0,1,3,5,7,8}, 1896, 1904),
  ({0,1,4,5,6,8}, 1896, 1904),
  ({0,2,3,4,7,8}, 1896, 1904),
  ({0,2,4,5,6,7}, 1896, 1904),
  ({1,2,3,4,6,8}, 1896, 1904),
  ({1,2,3,5,6,7}, 1896, 1904)]

theorem k33_valid : k33.valid = true := by decide +kernel
theorem k33_connected : Mesh.connectedOn k33.graph univ univ = true := by decide
theorem k33_band_cert :
    k33Bands.all (fun s => k33.cert s.1 s.2.1 s.2.2) = true := by decide +kernel
private def tree33 : Finset (Fin 9) := {0,1,2,3,6}
private def shore33 := V2MaskGraph.sides (m := 9) (n := 6) [14,16,32,61,0,0,59,0,0]
private def fs33 : List (Fin 9 × ℕ) := [(4,27),(5,45),(7,195),(8,325)]
private theorem k33_tree : isolates k33.graph tree33 shore33 := by unfold isolates; decide +kernel
private theorem k33_basis : ∀ p ∈ fs33, EvenEdges k33.graph (decode 9 p.2) ∧
    decode 9 p.2 \ tree33 = {p.1} := by unfold EvenEdges; decide +kernel
private theorem k33_chords : ∀ e ∉ tree33, e ∈ fs33.map Prod.fst := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem k33_all_cycles : Mesh.cycles k33.graph = (k33Bands.map Prod.fst).toFinset := by
  have h := mask_circuits k33.graph tree33 shore33 k33_tree fs33 k33_basis k33_chords
    (by decide +kernel)
  unfold MaskList at h
  rw [← h]
  decide +kernel
theorem k33_spectrum {s lo hi} (h : (s, lo, hi) ∈ k33Bands) :
    k33.law.map (lengthOn s) = Mixture.band k33.mass lo hi :=
  cycle_law _ (List.all_eq_true.mp k33_band_cert _ h)
theorem k33_gain :
    2*(4:ℝ)*k33.law.real Set.univ - (∫ x, lengthOn univ x ∂k33.law) = (19973910028225928464907836453842347/80000000000000000000000000000000000000:ℝ) := by
  rw [mass_eq _ k33_valid,mean_cost _ k33_valid]
  have gain : (2*4*k33.mass - (33323/16000000)*k33.cost : ℚ) = 19973910028225928464907836453842347/80000000000000000000000000000000000000 := by decide +kernel
  unfold tick
  have lifted := congrArg (Rat.cast : ℚ → ℝ) gain
  push_cast at lifted
  exact lifted

def tetraGraph : Mesh.Edges 6 4 := V2K14.graph

def tetra : Row 6 4 :=
  ⟨tetraGraph,
    #v[14093/50, 31807321/120475, 65284947/240950, 17071021/48190, 8556421/24095, 3519373/9638],
    #v[18899/50, 8473/25, 17271/50, 15569/50, 7817/25, 17197/50],
    #v[11931/50, 1481/5, 15161/50, 19333/50, 9686/25, 16103/50],
    10141950830768136716842176970731/29630000000000000000000000000000000000,
    15459827670871279564624591861751/44445000000000000000000000000000000000,
    15459827670871279564624591861751/222225000000000000000000000000000000000⟩

def tetraBands : List (Finset (Fin 6) × ℚ × ℚ) := [({0,1,3}, 22503/25, 25707/25),
  ({0,2,4}, 22698/25, 25902/25),
  ({1,2,5}, 22503/25, 25707/25),
  ({3,4,5}, 968, 27404/25),
  ({0,1,4,5}, 31108/25, 34338/25),
  ({0,2,3,5}, 31264/25, 34468/25),
  ({1,2,3,4}, 31108/25, 34338/25)]

theorem tetra_valid : tetra.valid = true := by decide +kernel
theorem tetra_connected : Mesh.connectedOn tetra.graph univ univ = true := by decide
theorem tetra_band_cert :
    tetraBands.all (fun s => tetra.cert s.1 s.2.1 s.2.2) = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem tetra_all_cycles : Mesh.cycles tetra.graph = (tetraBands.map Prod.fst).toFinset := by decide
theorem tetra_spectrum {s lo hi} (h : (s, lo, hi) ∈ tetraBands) :
    tetra.law.map (lengthOn s) = Mixture.band tetra.mass lo hi :=
  cycle_law _ (List.all_eq_true.mp tetra_band_cert _ h)
theorem tetra_gain :
    2*(3:ℝ)*tetra.law.real Set.univ - (∫ x, lengthOn univ x ∂tetra.law) = (7235869896252461270392108298228547829/5000000000000000000000000000000000000000000:ℝ) := by
  rw [mass_eq _ tetra_valid,mean_cost _ tetra_valid]
  have gain : (2*3*tetra.mass - (33323/16000000)*tetra.cost : ℚ) = 7235869896252461270392108298228547829/5000000000000000000000000000000000000000000 := by decide +kernel
  unfold tick
  have lifted := congrArg (Rat.cast : ℚ → ℝ) gain
  push_cast at lifted
  exact lifted

end DistinctCycleLengths.V2K14.Prescribed
