module
public import DistinctCycleLengths.V2K14WindowSupport
public import DistinctCycleLengths.V2K14AffineWindowData

/-! Endpoint checks for the 4,002 affine rows and the 44 moving
tetrahedra, followed by the support of the entire moving layer. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Window
open V2K14Fixed V2Completion MetricFamily MeasureTheory Set Finset

theorem fixed_affine_window : (family affineRows).cycleMeasure (Icc 0 maxLength)ᶜ = 0 :=
  affine_family_supported _ fixed_ends affineValid

theorem moving_affine_window : (family V2K14Moving.rows).cycleMeasure (Icc 0 maxLength)ᶜ = 0 :=
  affine_family_supported _ moving_ends V2K14Moving.valid

theorem band_window (w a b : ℚ) (ha : 0 ≤ a ∧ a ≤ 15365) (hb : 0 ≤ b ∧ b ≤ 15365) :
    Mixture.band w a b (Icc 0 maxLength)ᶜ = 0 := by
  have scaled (q : ℚ) (hq : 0 ≤ q ∧ q ≤ 15365) : tick*(q:ℝ) ∈ Icc 0 maxLength := by
    have n : 0 ≤ (q:ℝ) := by exact_mod_cast hq.1
    have b : (q:ℝ) ≤ 15365 := by exact_mod_cast hq.2
    unfold tick maxLength
    exact ⟨by positivity,by linarith only [b]⟩
  exact interval_supported _ _ _ (scaled a ha) (scaled b hb)

private theorem tetra_window : Tetra.packing.cycleMeasure (Icc 0 maxLength)ᶜ = 0 := by
  have ends : Tetra.rows.all (fun r => decide (∀ i : Fin 7, r.lo[i] ≤ 15365 ∧ r.hi[i] ≤ 15365)) := by decide +kernel
  rw [Tetra.packing_cycle_measure,Measure.finsetSum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [Measure.finsetSum_apply]
  refine sum_eq_zero fun k _ => ?_
  have h := of_decide_eq_true (List.all_eq_true.mp ends Tetra.rows[i] (List.getElem_mem ..))
  have hit := h k
  apply band_window
  · exact ⟨by positivity,by exact_mod_cast hit.1⟩
  · exact ⟨by positivity,by exact_mod_cast hit.2⟩

private theorem joined_window {I J : Type} [Fintype I] [Fintype J]
    (F : MetricFamily I) (G : MetricFamily J)
    (f : F.cycleMeasure (Icc 0 maxLength)ᶜ = 0) (g : G.cycleMeasure (Icc 0 maxLength)ᶜ = 0) :
    ∀ᵐ t ∂(F.join G).cycleMeasure, t ∈ Icc 0 maxLength := by
  rw [(join_budgets F G).2.2,ae_add_measure_iff]
  exact ⟨ae_iff.mpr f,ae_iff.mpr g⟩

theorem moving_window : ∀ᵐ t ∂V2K14Moving.packing.cycleMeasure, t ∈ Icc 0 maxLength :=
  joined_window (family V2K14Moving.rows) Tetra.packing moving_affine_window tetra_window

end DistinctCycleLengths.V2K14.Window
