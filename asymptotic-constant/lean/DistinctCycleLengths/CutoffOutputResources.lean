module

public import DistinctCycleLengths.CutoffRetained

/-! Separate global resource bounds for the weighted output (Lemma 4.7).
They control integrated rank and cost individually, including zero-mass
catalogue rows. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset MeasureTheory MetricFamily
open scoped Classical BigOperators ENNReal
noncomputable section
variable {m n k : ℕ} (G : Edges m n) (R : Outcome G k) (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ]
  (pos : ∀ᵐ w ∂μ, ∀ e, 0<w e)

include pos

omit [IsFiniteMeasure μ] in
theorem Outcome.tilt_sum (f : Piece G → (Fin m → ℝ) → ℝ) (h : ∀ p, Integrable (f p) μ) :
    (∑ p : Small G k, ∫ w, f p.val w ∂(Outcome.tilted G R μ p.val)) =
      ∫ w, ∑ p, R.weight w p*f p w ∂μ := by
  have int (p) : Integrable (fun w => R.weight w p*f p w) μ := by
    apply (h p).norm.mono' ((R.measurable p).aestronglyMeasurable.mul (h p).aestronglyMeasurable)
    filter_upwards [pos] with w hw
    have b := R.bounds (fun e => (hw e).le) p
    change ‖R.weight w p*f p w‖ ≤ ‖f p w‖
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg b.1]
    exact mul_le_of_le_one_left (abs_nonneg _) b.2
  rw [integral_finsetSum _ (fun p _ => int p)]
  simp_rw [Outcome.integral_tilted G R μ pos]
  let I (p : Piece G) := ∫ w, R.weight w p*f p w ∂μ
  let S := univ.filter (fun p : Piece G => ¬active G k p)
  change (∑ p : Small G k, I p.val) = ∑ p, I p
  have eq : (∑ p ∈ S, I p) = ∑ p : Small G k, I p.val :=
    sum_subtype S (fun _ => by simp [S]) I
  rw [← eq]
  apply sum_subset (filter_subset ..)
  intro p _ hp
  have a : active G k p := by simpa using hp
  simp [I,fun w => R.zero p a w]

omit [IsFiniteMeasure μ] in
theorem Outcome.cost_identity (ci : Integrable (lengthOn univ) μ) :
    (Outcome.output G R μ).integratedCost = ∫ w, ∑ p, R.weight w p*pieceCost G w p ∂μ := by
  rw [← Outcome.tilt_sum G R μ pos (fun p w => pieceCost G w p) (piece_integrable G μ pos ci)]
  apply sum_congr rfl
  intro p _
  change (∫ w, lengthOn univ w ∂(Outcome.tilted G R μ p.val).map (lengths G p.val)) = _
  rw [integral_map (measurable_lengths G _).aemeasurable (measurable_lengthOn _).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall (fun _ => restricted_cost G p.val _))

theorem Outcome.rank_identity :
    (Outcome.output G R μ).integratedRank = ∫ w, ∑ p, R.weight w p*(pieceRank G p:ℝ) ∂μ := by
  rw [← Outcome.tilt_sum G R μ pos (fun p _ => (pieceRank G p:ℝ)) (fun _ => integrable_const _)]
  apply sum_congr rfl
  intro p _
  let ρ := Outcome.tilted G R μ p.val
  change ((pieceRank G p.val:ℝ)*(ρ.map (lengths G p.val)).real Set.univ) = ∫ _, (pieceRank G p.val:ℝ) ∂ρ
  rw [integral_const,smul_eq_mul,measureReal_def,Measure.map_apply (measurable_lengths G _) MeasurableSet.univ,Set.preimage_univ]
  exact mul_comm ..

theorem stage_resources {c : ℝ} (rule : BalancedRule G c) (T dt : ℕ → ℝ) (hn : 0<n)
    (cn : 0 ≤ c) (hk : 2 ≤ k) (tp : ∀ i,0<T i) (dp : ∀ i,0≤dt i) (i)
    (ci : Integrable (lengthOn univ) μ) (conn : connectedOn G univ univ=true) :
    let F := Outcome.output G (stageOutcome G rule k T dt hn dp i) μ
    F.integratedRank ≤ ((m+1-n:ℕ):ℝ)*μ.real Set.univ ∧ F.integratedCost ≤ ∫ w,lengthOn univ w ∂μ := by
  let R := stageOutcome G rule k T dt hn dp i
  have good {w : Fin m → ℝ} (hw : ∀ e,0 < w e) (h : History m i) :
      Separate G (frozen G k (stageState G rule k T hn w i h)) := by
    have s := (valid_stage G rule k T hn w cn hk tp (fun e => (hw e).le) i h).1
    exact fun a ha b hb => s a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  have mixInt (f : Piece G → (Fin m → ℝ) → ℝ) (hi : ∀ p, Integrable (f p) μ) :
      Integrable (fun w => ∑ p,R.weight w p*f p w) μ := by
    apply integrable_finsetSum
    intro p _
    apply (hi p).norm.mono' ((R.measurable p).aestronglyMeasurable.mul (hi p).aestronglyMeasurable)
    filter_upwards [pos] with w wp
    change ‖R.weight w p*f p w‖ ≤ ‖f p w‖
    have b := R.bounds (fun e => (wp e).le) p
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg b.1]
    exact mul_le_of_le_one_left (abs_nonneg _) b.2
  constructor
  · rw [Outcome.rank_identity G R μ pos]
    have eq : ((m+1-n:ℕ):ℝ)*μ.real Set.univ = ∫ _, ((m+1-n:ℕ):ℝ) ∂μ := by rw [integral_const,smul_eq_mul,mul_comm]
    rw [eq]
    apply integral_mono_ae (mixInt _ (fun _ => integrable_const _)) (integrable_const _)
    filter_upwards [pos] with w hw
    rw [show (∑ p,R.weight w p*(pieceRank G p:ℝ)) = _ from stage_rowsum G rule k T dt hn i w (fun p => (pieceRank G p:ℝ))]
    apply le_trans _ (expectAt_const dt w i _).le
    apply expectAt_mono dt w dp (fun e => (hw e).le)
    intro h
    exact_mod_cast rank_resources G conn (good hw h)
  · rw [Outcome.cost_identity G R μ pos ci]
    apply integral_mono_ae (mixInt _ (piece_integrable G μ pos ci)) ci
    filter_upwards [pos] with w hw
    rw [show (∑ p,R.weight w p*pieceCost G w p) = _ from stage_rowsum G rule k T dt hn i w (pieceCost G w)]
    apply le_trans _ (expectAt_const dt w i _).le
    apply expectAt_mono dt w dp (fun e => (hw e).le)
    intro h
    exact cost_bound G _ (good hw h) univ (fun _ _ => subset_univ _) w (fun e => (hw e).le)

end
end DistinctCycleLengths.Mesh.Cutoff
