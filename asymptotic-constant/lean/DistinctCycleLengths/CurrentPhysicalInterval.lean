module
public import DistinctCycleLengths.CurrentVerifiedInterval
public import DistinctCycleLengths.V2K14MovingConfirmed
public import DistinctCycleLengths.V2K14MovingCompletionBound
public import DistinctCycleLengths.V2C8FullCatalogue

/-! Bounds on the graph coefficient in the revised manuscript. The
moving-only comparison uses no hypotheses. The full endpoint comparison
uses the fixed marginal bounds and the off-catalogue kernel theorem. -/
@[expose] public section
namespace DistinctCycleLengths.CurrentPaper
open MeasureTheory Filter V2.TwoState.Hull V2K14.Ledger

theorem moving_tree_interval :
    1.568942551587 < sharpCoefficient ∧ sharpCoefficient < 1.650072532254909 :=
  ⟨MovingCompletion.lower_of_moving_register moving_charge,five_graph_tree_interval.2⟩

theorem interval_of_fixed_and_off_catalogue
    (fixed : FixedProfile.CoversFixed) (outside : OffCatalogueEntropy) :
    (target:ℝ) ≤ sharpCoefficient^2 ∧
    1.575237708669818346654938 < sharpCoefficient ∧ sharpCoefficient < 1.57659245849 ∧
    (∀ᶠ n : ℕ in atTop, (n : ℝ) + 1.5752 * Real.sqrt n < extremalEdges n) ∧
    (∀ n : ℕ, 1 ≤ n → (extremalEdges n : ℝ) < n + 1.5766 * Real.sqrt n) := by
  obtain ⟨sq,lo⟩ := proposition_7_1_of_fixed fixed
  obtain ⟨hi,_⟩ := coefficient_bound_of_off_catalogue_entropy outside
  exact ⟨sq,lo,hi,numerical_prescribed_order lo hi⟩

end DistinctCycleLengths.CurrentPaper
