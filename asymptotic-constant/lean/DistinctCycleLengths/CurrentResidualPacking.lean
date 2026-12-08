module
public import DistinctCycleLengths.CurrentResidualMoments
public import DistinctCycleLengths.CurrentResidualData

/-! A single explicit residual measure for the full stated precision of
Proposition 7.1. The demand, available supply, and completion credit are
discharged internally before the remaining capacity comparison is used. -/
@[expose] public section
namespace DistinctCycleLengths.CurrentResidual
open V2Completion Set MeasureTheory
open scoped ENNReal
noncomputable section

def remainder : List Row → Measure ℝ
  | [] => 0
  | p::ps => weight p + remainder ps

structure Budget (ps : List Row) : Prop where
  finite : IsFiniteMeasure (remainder ps)
  support : ∀ᵐ t ∂remainder ps, 0<t ∧ t≤maxLength
  credit : (∫ t, completionValue t ∂remainder ps) = ((totals ps).credit:ℝ)/denominator
  demand : (∫⁻ t in Ici 2, demandDensity t ∂remainder ps) =
    ENNReal.ofReal (((totals ps).demand:ℝ)/denominator)
  supply : ENNReal.ofReal (((totals ps).supply:ℝ)/denominator) ≤ remainder ps reservoir

theorem budget (ps : List Row) (valid : ps.all (fun r => decide r.Valid) = true) : Budget ps := by
  induction ps with
  | nil =>
    constructor <;> simp [remainder,totals]
    infer_instance
  | cons r ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨vr,vt⟩ := valid
    obtain ⟨ft,st,ct,dt,xt⟩ := ih vt
    let _ := ft
    let _ := finite_weight r vr
    have sr := support_window r vr
    constructor
    · change IsFiniteMeasure (weight r + remainder ps)
      infer_instance
    · exact ae_add_measure_iff.mpr ⟨sr,st⟩
    · rw [remainder,integral_add_measure (integrable_value _ sr) (integrable_value _ st),
        credit_integral r vr,credit_scaled r vr,ct]
      simp [totals,Totals.add,add_div]
    · rw [remainder,Measure.restrict_add,lintegral_add_measure,demand_exact r vr,dt,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      simp [totals,Totals.add,add_div]
    · rw [remainder,Measure.add_apply]
      have bound := add_le_add (supply_bound r vr) xt
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at bound
      simpa [totals,Totals.add,add_div] using bound

private theorem exact_credit :
    requiredCredit ≤ ((totals certificate).credit:ℚ)/denominator := by
  rw [certificate_totals]
  decide +kernel

private theorem affordable :
    (totals certificate).demand ≤ (totals certificate).supply := by
  rw [certificate_totals]
  decide +kernel

/-- The measured completion credit, demanded mass and available reservoir
refer to the same concrete family of rational residual pieces. -/
theorem exact_residual_bounds :
    (requiredCredit:ℝ) ≤ ∫ t, completionValue t ∂remainder certificate ∧
    (∫⁻ t in Ici 2, demandDensity t ∂remainder certificate) ≤ remainder certificate reservoir := by
  obtain ⟨_,_,hc,hd,hs⟩ := budget certificate valid_certificate
  constructor
  · rw [hc]
    simpa using (Rat.cast_le (K:=ℝ)).2 exact_credit
  · rw [hd]
    apply le_trans _ hs
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (by exact_mod_cast affordable) (by positivity)

theorem proposition_7_1_of_physical_capacity
    (capacity : V2K14.physical.cycleMeasure + remainder certificate ≤ volume) :
    (V2K14.Ledger.target:ℝ) ≤ sharpCoefficient^2 ∧
    1.575237708669818346654938 < sharpCoefficient := by
  obtain ⟨finite,supp,_,_,_⟩ := budget certificate valid_certificate
  let _ := finite
  obtain ⟨credit,available⟩ := exact_residual_bounds
  have paid := complete_residual V2K14.physical (remainder certificate)
    V2K14.physical_admissible capacity supp available
  have lower : (V2K14.Ledger.target:ℝ) ≤ sharpCoefficient^2 := by
    rw [← physical_profit_add_credit]
    exact (add_le_add_right credit _).trans paid
  exact ⟨lower,V2K14.Ledger.coefficient_lt_from_profit lower⟩

end
end DistinctCycleLengths.CurrentResidual
