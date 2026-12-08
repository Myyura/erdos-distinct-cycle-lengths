module
public import DistinctCycleLengths.CurrentNumericalConsequences
public import DistinctCycleLengths.V2C8FullCatalogue
public import DistinctCycleLengths.CurrentCutoffMatching
public import DistinctCycleLengths.V2RationalCompleteness
public import DistinctCycleLengths.V2BlockTruncation
public import DistinctCycleLengths.V2K14MovingConfirmed

/-! Statements in the order of the revised manuscript. -/
@[expose] public section
namespace DistinctCycleLengths.CurrentPaper

alias proposition_4_1 := V2.proposition_5_1
alias lemma_4_3 := V2.lemma_5_3
alias theorem_4_4 := V2.theorem_5_4
alias theorem_4_5 := V2.theorem_5_5
alias theorem_4_6 := V2.theorem_5_6
alias corollary_4_7 := V2.corollary_5_7
alias lemma_6_1 := lemma_4_1

/-- The printed lower endpoint from the full-precision packing comparison. -/
theorem proposition_7_1 (fixed : V2K14.Ledger.FixedProfile.CoversFixed) :
    1.575237 < sharpCoefficient := by
  exact lt_trans (by norm_num) (V2K14.Ledger.proposition_7_1_of_fixed fixed).2

/-- The numerical prescribed-order bounds in Section 1.2. -/
theorem prescribed_order_of_packing_and_kernel
    (fixed : V2K14.Ledger.FixedProfile.CoversFixed)
    (outside : V2.TwoState.Hull.OffCatalogueEntropy) :
    (∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) + 1.575237 * Real.sqrt n < extremalEdges n) ∧
    (∀ n : ℕ, 1 ≤ n → (extremalEdges n : ℝ) < n + 1.5766 * Real.sqrt n) :=
  prescribed_order_of_coefficient_bounds (proposition_7_1 fixed)
    (V2.TwoState.Hull.coefficient_bound_of_off_catalogue_entropy outside).2

end DistinctCycleLengths.CurrentPaper
