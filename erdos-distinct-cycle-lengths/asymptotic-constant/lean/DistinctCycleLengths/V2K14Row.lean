module
public import DistinctCycleLengths.V2AffineRows
public import DistinctCycleLengths.CertificateTemplates

/-! Six-edge affine rows in the moving layer of the K14 certificate.
The seven edge sets are independently checked against the graph definition. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14
open Certificate Set Finset MeasureTheory MetricFamily
open scoped ENNReal

structure SixRow where
  sourceIndex : ℕ
  mass : ℕ
  start : Vector ℕ 6
  finish : Vector ℕ 6

def Q : ℕ := 10^23
def cycles : List (Finset (Fin 6)) := [
  {0,1,3},{0,2,4},{1,2,5},{3,4,5},{0,1,4,5},{0,2,3,5},{1,2,3,4}]

def graph : Mesh.Edges 6 4 := labelled Shape.tetrahedron

set_option maxRecDepth 4000 in
theorem graph_cycles : Mesh.cycles graph = cycles.toFinset := by decide

theorem cycles_nodup : cycles.Nodup := by decide

def endpoint (v : Vector ℕ 6) (s : Finset (Fin 6)) := ∑ e ∈ s, v[e]

def SixRow.valid (r : SixRow) : Bool :=
  decide (0 < r.mass) && r.start.toList.all (0 < ·) && r.finish.toList.all (0 < ·) &&
    cycles.all (fun s => endpoint r.start s != endpoint r.finish s)

def SixRow.costNum (r : SixRow) := r.mass*(endpoint r.start univ + endpoint r.finish univ)

noncomputable section
def tick : ℝ := 33323/16000000
def SixRow.weight (r : SixRow) : ℝ := r.mass/(Q : ℝ)
def ends (v : Vector ℕ 6) (i : Fin 6) : ℝ := tick*v[i]
def SixRow.law (r : SixRow) := V2Affine.law r.weight (ends r.start) (ends r.finish)
def SixRow.band (r : SixRow) (s : Finset (Fin 6)) := V2Affine.intervalLaw r.weight
  (tick*endpoint r.start s) (tick*endpoint r.finish s)

theorem length_ends (v : Vector ℕ 6) (s : Finset (Fin 6)) :
    lengthOn s (ends v) = tick*(endpoint v s : ℝ) := by
  simp [lengthOn, ends, endpoint, mul_sum]

theorem positive_ends {v : Vector ℕ 6} (hv : v.toList.all (0 < ·) = true) (i : Fin 6) :
    0 < ends v i := by
  have h := List.all_eq_true.mp hv v[i] (by simp)
  have hpos : 0 < v[i] := of_decide_eq_true h
  exact mul_pos (by norm_num [tick]) (Nat.cast_pos.mpr hpos)

theorem row_measure (r : SixRow) (hr : r.valid = true) :
    (∑ s ∈ Mesh.cycles graph, r.law.map (lengthOn s)) =
      (cycles.map r.band).sum := by
  simp only [SixRow.valid, Bool.and_eq_true] at hr
  have tail := hr.2
  rw [graph_cycles, List.sum_toFinset _ cycles_nodup]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  have ne : endpoint r.start s ≠ endpoint r.finish s := by
    simpa using List.all_eq_true.mp tail s hs
  have dne : lengthOn s (ends r.start) ≠ lengthOn s (ends r.finish) := by
    simpa only [length_ends, ne_eq, mul_right_inj' (by norm_num [tick] : tick ≠ 0), Nat.cast_inj] using ne
  rw [SixRow.law, V2Affine.cycle_marginal _ _ _ _ dne, length_ends, length_ends, SixRow.band]

theorem row_cost (r : SixRow) :
    (∫ x, lengthOn univ x ∂r.law) = tick*(r.costNum:ℝ)/(2*Q) := by
  have hw : 0 ≤ r.weight := by unfold SixRow.weight; positivity
  rw [SixRow.law, V2Affine.mean_cost _ hw, length_ends, length_ends]
  simp [SixRow.weight, SixRow.costNum, Q]
  ring

theorem row_rank (r : SixRow) :
    3 * r.law.real Set.univ = (3*r.mass:ℕ)/(Q:ℝ) := by
  have hw : 0 ≤ r.weight := by unfold SixRow.weight; positivity
  rw [measureReal_def, SixRow.law, V2Affine.law_mass, ENNReal.toReal_ofReal hw]
  simp [SixRow.weight]
  ring

end
end DistinctCycleLengths.V2K14
