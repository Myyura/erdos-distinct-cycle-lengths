module
public import DistinctCycleLengths.StructureFirstThreshold

/-! Rank mass of the actual stations and independent background blocks.
A uniform tail bound entails both required tightness statements, including
the cost of large-cycle background rows restricted to nonnegative profit. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset Filter MeasureTheory MetricFamily Mesh Mesh.Subdivision MetricTrees Exhaustion Stations
open scoped Classical Topology
noncomputable section

def returnedRank {m n : ℕ} {G : Edges m n} (r : Row G) (h : ℕ) : ℕ := match r with
  | .background _ => if h<m+1-n then m+1-n else 0
  | .stations t => (Row.stations t).rankTail h

def returnedTail (d : Decorated) (h : ℕ) : ℝ :=
  ∑ i,(returnedRank (d.data.row i) h:ℝ)*(d.carrier.model.law i).real Set.univ

theorem returned_station {m n : ℕ} {G : Edges m n} (r : Row G) {h g : ℕ} (le : h≤g) :
    r.rankTail g ≤ returnedRank r h := by
  cases r with
  | background b => exact Nat.zero_le _
  | stations t =>
    apply sum_le_sum
    intro i _
    split_ifs <;> omega

theorem affordable_cost_le {m : ℕ} (μ : Measure (Fin m→ℝ)) [IsFiniteMeasure μ]
    (ci : Integrable (lengthOn univ) μ) (b : ℕ) :
    (∫ x in {x | lengthOn univ x≤2*(b:ℝ)},lengthOn univ x ∂μ) ≤ 2*(b:ℝ)*μ.real Set.univ := by
  let U := {x : Fin m→ℝ | lengthOn univ x≤2*(b:ℝ)}
  have le : ∀ᵐ x ∂μ.restrict U,lengthOn univ x≤2*(b:ℝ) :=
    ae_restrict_mem (measurableSet_le (measurable_lengthOn _) measurable_const)
  have cost := integral_mono_ae (ci.integrableOn (s:=U)) (integrable_const _) le
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_comm (μ.real U)] at cost
  exact cost.trans (mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _) (by simp)) (by positivity))

theorem returned_background {m n : ℕ} {G : Edges m n} (r : Row G) (conn : spans G univ)
    (μ : Measure (Fin m→ℝ)) [IsFiniteMeasure μ] (ci : Integrable (lengthOn univ) μ) {h g : ℕ} (le : 2^h≤g) :
    r.backgroundCost g μ ≤ 2*(returnedRank r h:ℝ)*μ.real Set.univ := by
  cases r with
  | stations t => change 0≤_; positivity
  | background b =>
    by_cases many : g<(cycles G).card
    · have it := cycles_plus_one_le_pow G conn
      have high : h<m+1-n := by
        by_contra! low
        have pow := Nat.pow_le_pow_right (show 0<2 by decide) low
        omega
      simpa [Row.backgroundCost,many,returnedRank,high] using affordable_cost_le μ ci (m+1-n)
    · simp only [Row.backgroundCost,many,ite_false]
      positivity

theorem tight_of_returned {S : ℕ→Decorated}
    (small : ∀ ε : ℝ,0<ε → ∃ h : ℕ,∀ j,returnedTail (S j) h ≤ ε) : Tight S := by
  intro ε ep
  obtain ⟨h,low⟩ := small (ε/2) (half_pos ep)
  refine ⟨max h (2^h),?_⟩; intro g gg
  exact .of_forall fun j => by
    let d := S j
    have s : d.data.stationTail g ≤ returnedTail d h :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (returned_station (d.data.row i) ((le_max_left ..).trans gg))) measureReal_nonneg)
    have b : d.data.backgroundTail g ≤ 2*returnedTail d h := by
      unfold Decoration.backgroundTail returnedTail
      rw [mul_sum]; apply sum_le_sum; intro i _
      let := (d.carrier.adm i).1
      have conn : spans (d.carrier.model.graph i) univ := by
        simpa [spans] using (cut_iff_vertex _ _).mp (d.carrier.adm i).2.1
      exact (returned_background _ conn _ (d.carrier.adm i).2.2.2 ((le_max_right ..).trans gg)).trans_eq (mul_assoc ..)
    exact ⟨s.trans ((low j).trans (half_le_self ep.le)),b.trans (by linarith only [low j])⟩

end
end DistinctCycleLengths.Structure
