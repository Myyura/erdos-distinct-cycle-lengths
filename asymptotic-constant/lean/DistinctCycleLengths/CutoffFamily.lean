module

public import DistinctCycleLengths.CutoffMeasurable
public import DistinctCycleLengths.MeshChordGraph

/-! Realizing the retained blocks as a finite Borel metric family. There
is one type for each small labelled cyclic block of the source graph. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset MeasureTheory MetricFamily BlockSplit Subdivision EarCount
open scoped Classical BigOperators ENNReal
noncomputable section
variable {m n k : ℕ} (G : Edges m n)
abbrev Small (k : ℕ) := {p : Piece G // ¬active G k p}

def lengths (p : Piece G) (w : Fin m → ℝ) := fun i => w (edgeEmbedding (edges G p) i)
theorem measurable_lengths (p : Piece G) : Measurable (lengths G p) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem restricted_cost (p : Piece G) (w : Fin m → ℝ) :
    lengthOn univ (lengths G p w) = pieceCost G w p := by
  rw [pieceCost,← sum_coe_sort (edges G p) w]
  exact (edges G p).equivFin.symm.sum_comp (fun i => w i.val)

theorem restricted_length (p : Piece G) (C : Finset (Fin (edges G p).card)) (w : Fin m → ℝ) :
    lengthOn C (lengths G p w) = lengthOn (C.map (edgeEmbedding (edges G p))) w := by
  simp [lengthOn,lengths]

variable (hn : 0<n) (dt : ℝ) (t : ℕ) (μ : Measure (Fin m → ℝ))
def tilted (p : Piece G) := μ.withDensity (fun w => ENNReal.ofReal (rowWeight G k hn dt t w p))
def output : MetricFamily (Small G k) where
  edges p := (edges G p.val).card
  vertices p := (verts G p.val).card
  graph p := encoded G p.val.property.2.1
  law p := (tilted (k:=k) G hn dt t μ p.val).map (lengths G p.val)

theorem tilted_le (pos : ∀ᵐ w ∂μ, ∀ e, 0 < w e) (dp : 0 ≤ dt) (p : Piece G) :
    tilted (k:=k) G hn dt t μ p ≤ μ := by
  apply le_trans _ withDensity_one.le
  apply withDensity_mono
  filter_upwards [pos] with w wp
  exact ENNReal.ofReal_le_one.mpr (rowWeight_bounds G k hn dp t (fun e => (wp e).le) p).2

theorem integral_tilted (pos : ∀ᵐ w ∂μ, ∀ e, 0 < w e) (dp : 0 ≤ dt) (p : Piece G)
    (f : (Fin m → ℝ) → ℝ) :
    ∫ w, f w ∂tilted (k:=k) G hn dt t μ p = ∫ w, rowWeight G k hn dt t w p*f w ∂μ := by
  rw [tilted,integral_withDensity_eq_integral_toReal_smul (measurable_rowWeight G k hn dt t p).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [pos] with w wp
  rw [ENNReal.toReal_ofReal (rowWeight_bounds G k hn dp t (fun e => (wp e).le) p).1,smul_eq_mul]

theorem piece_integrable (pos : ∀ᵐ w ∂μ, ∀ e, 0 < w e) (cost : Integrable (lengthOn univ) μ) (p : Piece G) :
    Integrable (fun w => pieceCost G w p) μ := by
  apply cost.mono' (measurable_lengthOn _).aestronglyMeasurable
  filter_upwards [pos] with w wp
  rw [Real.norm_eq_abs,lengthOn,abs_of_nonneg (sum_nonneg fun e _ => (wp e).le)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => (wp e).le)

theorem output_admissible [IsFiniteMeasure μ] (pos : ∀ᵐ w ∂μ, ∀ e, 0 < w e)
    (cost : Integrable (lengthOn univ) μ) (dp : 0 ≤ dt) : (output (k:=k) G hn dt t μ).Admissible := by
  intro a
  let p := a.val
  let ρ := tilted (k:=k) G hn dt t μ p
  have dom : ρ ≤ μ := tilted_le G hn dt t μ pos dp p
  let := isFiniteMeasure_of_le μ dom
  have bc := block_connected (encoded_block G p.property.2.1 p.property.2.2)
  change IsFiniteMeasure (ρ.map (lengths G p)) ∧ _ ∧ (∀ᵐ w ∂ρ.map (lengths G p), ∀ e, 0 < w e) ∧ Integrable (lengthOn univ) (ρ.map (lengths G p))
  refine ⟨Measure.isFiniteMeasure_map ρ _,(cut_iff_vertex _ _).mpr ?_,?_,?_⟩
  · change VertexConnected (encoded G p.property.2.1) (fun v => v ∈ univ) (fun _ => True)
    simpa using bc
  · apply (ae_map_iff (measurable_lengths G p).aemeasurable ?_).mpr
    · filter_upwards [ae_mono dom pos] with w wp e using wp _
    · simp only [Set.ofPred_forall]; exact MeasurableSet.iInter (fun e => measurableSet_lt measurable_const (measurable_pi_apply e))
  · apply (integrable_map_measure (measurable_lengthOn _).aestronglyMeasurable (measurable_lengths G p).aemeasurable).mpr
    change Integrable (fun w => lengthOn univ (lengths G p w)) ρ
    simp_rw [restricted_cost]
    exact (piece_integrable G μ pos cost p).mono_measure dom

theorem output_count (a : Small G k) : (cycles ((output G hn dt t μ).graph a)).card ≤ k^2 := by
  exact (leaf_estimates G (fun _ => 0) a.val.property.2.1).1.trans (Nat.le_of_not_gt a.property)

theorem weighted_profit_integrable [IsFiniteMeasure μ] (pos : ∀ᵐ w ∂μ, ∀ e, 0 < w e)
    (cost : Integrable (lengthOn univ) μ) (dp : 0 ≤ dt) (p : Piece G) :
    Integrable (fun w => rowWeight G k hn dt t w p * profit G w p) μ := by
  have ip : Integrable (fun w => profit G w p) μ := (integrable_const _).sub (piece_integrable G μ pos cost p)
  apply ip.norm.mono' ((measurable_rowWeight G k hn dt t p).mul (measurable_profit G p)).aestronglyMeasurable
  filter_upwards [pos] with w wp
  have b := rowWeight_bounds G k hn dp t (fun e => (wp e).le) p
  change ‖rowWeight G k hn dt t w p * profit G w p‖ ≤ ‖profit G w p‖
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg b.1]
  exact mul_le_of_le_one_left (abs_nonneg _) b.2

theorem output_profit [IsFiniteMeasure μ] (pos : ∀ᵐ w ∂μ, ∀ e, 0 < w e)
    (cost : Integrable (lengthOn univ) μ) (dp : 0 ≤ dt) :
    2*(output (k:=k) G hn dt t μ).integratedRank-(output (k:=k) G hn dt t μ).integratedCost =
      ∫ w, ∑ p, rowWeight G k hn dt t w p * profit G w p ∂μ := by
  let rate := fun (p : Piece G) w => rowWeight G k hn dt t w p
  have int (p : Piece G) : Integrable (fun w => rate p w * profit G w p) μ := by
    exact weighted_profit_integrable G hn dt t μ pos cost dp p

  rw [integral_finsetSum _ (fun p _ => int p),integratedRank,integratedCost,mul_sum,← sum_sub_distrib]
  have small (p : Small G k) :
      2*((((output G hn dt t μ).edges p+1-(output G hn dt t μ).vertices p : ℕ):ℝ)*
        ((output G hn dt t μ).law p).real Set.univ) -
      ∫ w, lengthOn univ w ∂(output G hn dt t μ).law p =
      ∫ w, rate p.val w * profit G w p.val ∂μ := by
    let a := p.val
    let ρ := tilted (k:=k) G hn dt t μ a
    have dom : ρ ≤ μ := tilted_le G hn dt t μ pos dp a
    let := isFiniteMeasure_of_le μ dom
    rw [← integral_tilted G hn dt t μ pos dp a (fun w => profit G w a)]
    change 2*(_ * (ρ.map (lengths G a)).real Set.univ) - (∫ w, lengthOn univ w ∂ρ.map (lengths G a)) =
      ∫ w, (2*(pieceRank G a:ℝ)-pieceCost G w a) ∂ρ
    rw [integral_sub (integrable_const _) ((piece_integrable G μ pos cost _).mono_measure dom),
      integral_const,integral_map (measurable_lengths G a).aemeasurable (measurable_lengthOn _).aestronglyMeasurable]
    simp only [restricted_cost,measureReal_def,Measure.map_apply (measurable_lengths _ _ ) MeasurableSet.univ,
      Set.preimage_univ,smul_eq_mul]
    change 2*((pieceRank G a:ℝ)*_) - _ = _; ring
  simp_rw [small]
  let I (p : Piece G) := ∫ w, rate p w * profit G w p ∂μ
  let S := univ.filter (fun p : Piece G => ¬active G k p)
  change (∑ p : Small G k, I p.val) = ∑ p, I p
  have eq : (∑ p ∈ S, I p) = ∑ p : Small G k, I p.val :=
    sum_subtype S (fun _ => by simp [S]) I
  rw [← eq]
  apply sum_subset (filter_subset ..)
  intro p _ hp
  have active' : active G k p := by simpa using hp
  have zero (w) : rate p w = 0 := by simp [rate,rowWeight,frozen,active']
  simp [I,zero]

end
end DistinctCycleLengths.Mesh.Cutoff
