module
public import DistinctCycleLengths.StationPieceLaw

/-! The row of the input law is first restricted to nonnegative profit.
Each selected block then drops its own negative-profit lengths. Both
exceptional-cost bounds hold for these same metric laws. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset MeasureTheory MetricFamily Mesh Mesh.Cutoff Exhaustion
open scoped Classical
noncomputable section
variable {m n : ℕ} (G : Edges m n) (μ : Measure (Fin m→ℝ)) [IsFiniteMeasure μ]
    (pos : ∀ᵐ x ∂μ,∀ e,0<x e) (ci : Integrable (lengthOn univ) μ)

include ci in
private theorem profitable_restriction (b : ℝ) :
    let S := {x : Fin m→ℝ | lengthOn univ x≤2*b}
    2*b*μ.real Set.univ-(∫ x,lengthOn univ x ∂μ) ≤ 2*b*(μ.restrict S).real Set.univ-(∫ x in S,lengthOn univ x ∂μ) := by
  intro S
  have sm : MeasurableSet S := measurableSet_le (measurable_lengthOn _) measurable_const
  have f : Integrable (fun x => 2*b-lengthOn univ x) μ := (integrable_const _).sub ci
  have bad : (∫ x in Sᶜ,2*b-lengthOn univ x ∂μ) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem sm.compl] with x hx
    exact sub_nonpos.mpr (le_of_lt (lt_of_not_ge hx))
  have sum := integral_add_compl sm f
  have eq (ν : Measure (Fin m→ℝ)) [IsFiniteMeasure ν] (h : Integrable (lengthOn univ) ν) :
      (∫ x,2*b-lengthOn univ x ∂ν) = 2*b*ν.real Set.univ-(∫ x,lengthOn univ x ∂ν) := by
    rw [integral_sub (integrable_const _) h,integral_const,smul_eq_mul,mul_comm (ν.real Set.univ)]
  rw [eq (μ.restrict S) ci.integrableOn,eq μ ci] at sum
  linarith only [sum,bad]

include pos ci in
theorem families_of_piece_partition (good pending : Finset (Mesh.Cutoff.Piece G))
    (dis : Disjoint good pending) (sep : Separate G (good ∪ pending))
    {k : ℕ} {δ c B loss : ℝ} (ready : ∀ p∈good, PieceReady G k δ c B p)
    (ln : 0≤loss) (rankLoss : 2*((m+1-n:ℕ):ℝ)-loss ≤ 2*(∑ p∈good∪pending,(pieceRank G p:ℝ))) :
    ∃ O U : Family,O.Ready k δ c B ∧ O.cycles+U.cycles≤∑ s∈cycles G,μ.map (lengthOn s) ∧
      2*((m+1-n:ℕ):ℝ)*μ.real Set.univ-(∫ x,lengthOn univ x ∂μ)-loss*μ.real Set.univ ≤ O.profit+U.profit ∧
      U.cost≤2*(∑ p∈pending,(pieceRank G p:ℝ))*μ.real Set.univ ∧
      U.cost≤∫ x in {x : Fin m→ℝ | lengthOn univ x≤2*((m+1-n:ℕ):ℝ)},lengthOn univ x ∂μ := by
  let S := {x : Fin m→ℝ | lengthOn univ x≤2*((m+1-n:ℕ):ℝ)}
  let ν := μ.restrict S
  have vp : ∀ᵐ x ∂ν,∀ e,0<x e := ae_mono Measure.restrict_le_self pos
  have vc : Integrable (lengthOn univ) ν := ci.integrableOn
  let O := pieceFamily G ν good vp vc
  let U := pieceFamily G ν pending vp vc
  obtain ⟨orr,oc,oq⟩ := piece_bills G ν good vp vc
  obtain ⟨urr,uc,uq⟩ := piece_bills G ν pending vp vc
  have pr := O.prune_spec
  have pu := U.prune_spec
  have mass : ν.real Set.univ≤μ.real Set.univ := by
    change (μ.restrict _).real _ ≤ _
    rw [measureReal_restrict_apply_univ]
    exact measureReal_mono (Set.subset_univ _) (by simp)
  have each (p : Mesh.Cutoff.Piece G) := piece_integrable G ν vp vc p
  have cost : O.cost+U.cost≤∫ x,lengthOn univ x ∂ν := by
    rw [show O.cost=_ from oc,show U.cost=_ from uc,← integral_add (integrable_finsetSum _ (fun p _ => each p)) (integrable_finsetSum _ (fun p _ => each p))]
    apply integral_mono_ae ((integrable_finsetSum _ (fun p _ => each p)).add (integrable_finsetSum _ (fun p _ => each p))) vc
    filter_upwards [vp] with x hx
    simp only [Pi.add_apply]
    rw [← sum_union dis]
    exact cost_bound G _ sep univ (fun _ _ => subset_univ _) x (fun e => (hx e).le)
  refine ⟨O.prune,U.prune,piece_ready G ν good vp vc ready,?_,?_,?_,?_⟩
  · apply (add_le_add pr.1 pu.1).trans
    rw [show O.cycles=_ from oq,show U.cycles=_ from uq,← sum_union dis]
    apply (piece_cycle_bound G ν _ sep).trans
    exact sum_le_sum (fun s _ => Measure.map_mono Measure.restrict_le_self (measurable_lengthOn s))
  · have order := mul_le_mul_of_nonneg_right rankLoss (measureReal_nonneg (μ:=ν) (s:=Set.univ))
    rw [sum_union dis] at order
    have net := profitable_restriction μ ci ((m+1-n:ℕ):ℝ)
    change _ ≤ 2*((m+1-n:ℕ):ℝ)*ν.real Set.univ - _ at net
    have allow := mul_le_mul_of_nonneg_left mass ln
    have r1 : O.rank = _ := orr
    have r2 : U.rank = _ := urr
    apply le_trans _ (add_le_add pr.2.2.2 pu.2.2.2)
    unfold Family.profit
    rw [r1,r2]
    linarith only [order,cost,net,allow]
  · have r : U.rank = _ := urr
    have mono := mul_le_mul_of_nonneg_left mass (sum_nonneg (fun _ _ => Nat.cast_nonneg _ ) :
      0≤∑ p∈pending,(pieceRank G p:ℝ))
    have h := U.prune.affordable_cost U.prune_affordable
    rw [← r] at mono
    linarith only [h,pu.2.1,mono]
  · exact pu.2.2.1.trans ((le_add_of_nonneg_left O.cost_nonneg).trans cost)

end
end DistinctCycleLengths.Stations
