module
public import DistinctCycleLengths.CurrentCompletion
public import DistinctCycleLengths.V2K14CertifiedLedger
import Mathlib.MeasureTheory.Function.Floor

/-! Consequences of the actual 15,365-cell sweep for completion. The fixed
capacity and rounded moving load leave all five cells meeting J empty. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger
open MeasureTheory Set V2Completion
open scoped ENNReal
noncomputable section

def scale : ℤ := 10^23
def cellWidth : ℝ := 33323/16000000

/-- Upper occupied density in units of the decimal scale, including the
fixed envelope and all active rounded-up affine bands. -/
def ceilingAt (x : ℤ) : List (ℤ × ℤ) → ℕ → ℤ
  | [], _ => 0
  | (d,c)::_, 0 => scale+x+d-c
  | (d,_)::cs, i+1 => ceilingAt (x+d) cs i

private theorem ceiling_le {cs : List (ℤ × ℤ)} {x y : ℤ} (ok : Scan x cs y) (i : ℕ) :
    ceilingAt x cs i ≤ scale := by
  induction cs generalizing x i with
  | nil => norm_num [ceilingAt,scale]
  | cons row cs ih =>
    obtain ⟨d,c⟩ := row
    unfold Scan at ok
    simp only [scan] at ok
    split at ok <;> rename_i h
    · cases i with
      | zero => simp only [ceilingAt]; have := h.2; unfold minimumSlack at this; omega
      | succ i => exact ih ok i
    · contradiction

def ledgerEnvelope (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((ceilingAt 0 cells ⌊t/cellWidth⌋₊ : ℝ)/scale)

theorem ledgerEnvelope_le_one (t : ℝ) : ledgerEnvelope t ≤ 1 := by
  have h := ceiling_le combined_cells ⌊t/cellWidth⌋₊
  have cast : (ceilingAt 0 cells ⌊t/cellWidth⌋₊ : ℝ) ≤ (scale:ℝ) := by exact_mod_cast h
  exact ENNReal.ofReal_le_one.mpr ((div_le_one (by norm_num [scale])).mpr cast)

theorem ledgerEnvelope_measurable : Measurable ledgerEnvelope := by
  have shape : Measurable (fun n : ℕ => ENNReal.ofReal ((ceilingAt 0 cells n:ℝ)/scale)) :=
    measurable_of_countable _
  exact shape.comp (Nat.measurable_floor.comp (measurable_id.div_const cellWidth))

set_option maxRecDepth 5000 in
private theorem J_cells : ([640,641,642,643,644] : List ℕ).all
    (fun i => decide (ceilingAt 0 cells i = 0)) := by decide +kernel

theorem ledgerEnvelope_reservoir {t : ℝ} (ht : t∈reservoir) : ledgerEnvelope t = 0 := by
  have lo : 640 ≤ ⌊t/cellWidth⌋₊ := Nat.le_floor (by unfold cellWidth; linarith [ht.1])
  have hi : ⌊t/cellWidth⌋₊ < 645 := (Nat.floor_lt' (by decide)).mpr (by
    unfold cellWidth; linarith [ht.2])
  have mem : ⌊t/cellWidth⌋₊ ∈ ([640,641,642,643,644] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
  have hz := of_decide_eq_true (List.all_eq_true.mp J_cells _ mem)
  simp [ledgerEnvelope,hz]

/-- Any finer polynomial envelope may be capped by the independently
checked cell ceilings. This envelope already supplies all of J. -/
def capped (h : ℝ → ℝ≥0∞) (t : ℝ) := min (h t) (ledgerEnvelope t)

theorem capped_supply (h : ℝ → ℝ≥0∞) :
    (residualOf (capped h)) reservoir = 1/100 := by
  rw [residualOf,withDensity_apply _ (show MeasurableSet reservoir from measurableSet_Ioo)]
  have density : (fun t => 1-capped h t) =ᵐ[capacityWindow.restrict reservoir]
      (fun _ => (1:ℝ≥0∞)) := by
    filter_upwards [ae_restrict_mem (μ := capacityWindow) (show MeasurableSet reservoir from measurableSet_Ioo)] with t ht
    simp [capped,ledgerEnvelope_reservoir ht]
  rw [lintegral_congr_ae density,lintegral_const,one_mul,Measure.restrict_apply_univ,
    capacityWindow,Measure.restrict_apply (show MeasurableSet reservoir from measurableSet_Ioo)]
  have sub : reservoir ⊆ Ioo 0 maxLength := by
    intro t ht
    unfold maxLength
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [inter_eq_left.mpr sub,reservoir,Real.volume_Ioo]
  norm_num [ENNReal.ofReal_div_of_pos]

theorem proposition_7_1_of_capped_sweep (h : ℝ → ℝ≥0∞) (hm : Measurable h)
    (cover : V2K14.physical.cycleMeasure ≤ capacityWindow.withDensity (capped h))
    (load : (∫⁻ t in Ici 2, demandDensity t ∂residualOf (capped h)) ≤
      (5659098128144784867 / 50000000000000000000000 : ℝ≥0∞))
    (credit : (requiredCredit:ℝ) ≤ ∫ t, completionValue t ∂residualOf (capped h)) :
    (target:ℝ) ≤ sharpCoefficient^2 ∧ 1.575237708669818346654938 < sharpCoefficient :=
  proposition_7_1_of_sweep (capped h) (hm.min ledgerEnvelope_measurable)
    (Filter.Eventually.of_forall (fun t => (min_le_right _ _).trans (ledgerEnvelope_le_one t)))
    cover (capped_supply h).ge load credit

end
end DistinctCycleLengths.V2K14.Ledger
