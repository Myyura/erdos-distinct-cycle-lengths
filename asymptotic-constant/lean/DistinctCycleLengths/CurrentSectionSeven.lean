module
public import DistinctCycleLengths.CurrentLedgerWindow
public import DistinctCycleLengths.CurrentNumericalConsequences
public import DistinctCycleLengths.CurrentShortCertificate
public import DistinctCycleLengths.V2C8WheelReduction

/-! The two Section 7 bounds for the same simple-graph coefficient and the
prescribed-order inequalities from the introduction, with their remaining
certificate and structural hypotheses. -/
@[expose] public section
namespace DistinctCycleLengths.CurrentPaper
open Filter MeasureTheory Set RigidApex SimpleGraph V2Completion V2K14.Ledger V2.TwoState.Hull
open scoped ENNReal
noncomputable section

/-- The structural input is restricted to irreducible kernels outside the
finite catalogue and the families paid for by uniform witnesses. -/
def remainingKernelWeights : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    VertexConnectivity H 3 → DistinctCycleLengths.V2.ThreeCut.NoThreeCut H →
    (∀ i, ¬(explicitKernel i).represents (ends H)) →
    (∀ j, ¬(Kernels.diagonalDiagram j).represents (ends H)) →
    ¬ wheelOrClique (ends H) → (numberedKernel (ends H)).hasEntropyWeights

/-- Corollary 7.2 combined with Proposition 7.1. The density, demand and
credit refer to the same packing. The finite graph hypotheses refer to the
uncertified part of the numbered diagonal catalogue. -/
theorem corollary_7_2 (h : ℝ → ℝ≥0∞) (hm : Measurable h)
    (cover : V2K14.physical.cycleMeasure ≤ capacityWindow.withDensity (capped h))
    (load : (∫⁻ t in Ici 2, demandDensity t ∂residualOf (capped h)) ≤
      (5659098128144784867 / 50000000000000000000000 : ℝ≥0∞))
    (credit : (requiredCredit : ℝ) ≤ ∫ t, completionValue t ∂residualOf (capped h))
    (diagonal : ∀ j : Fin 8000, ¬verifiedDiagonal j →
      (Kernels.diagonalDiagram j).hasDiagonalTable)
    (outside : remainingKernelWeights) :
    1.5752 < sharpCoefficient ∧ sharpCoefficient < 1.57659245849 ∧
    sharpCoefficient < 1.5766 ∧
    (∀ᶠ n : ℕ in atTop, (n : ℝ) + 1.5752 * Real.sqrt n < extremalEdges n) ∧
    (∀ n : ℕ, 1 ≤ n → (extremalEdges n : ℝ) < n + 1.5766 * Real.sqrt n) := by
  obtain ⟨_, lower⟩ := proposition_7_1_of_capped_sweep h hm cover load credit
  obtain ⟨upper, rounded⟩ := coefficient_bound_of_remaining_kernel_weights diagonal outside
  exact ⟨lt_trans (by norm_num) lower, upper, rounded, numerical_prescribed_order lower upper⟩

/-- At the precision of the abstract, four short intervals yield the lower
bound. No calculated long-chain demand or completion-profit integral is
needed as a hypothesis. -/
theorem headline_interval
    (cover : V2K14.physical.cycleMeasure ≤ capacityWindow.withDensity ledgerEnvelope)
    (diagonal : ∀ j : Fin 8000, ¬verifiedDiagonal j →
      (Kernels.diagonalDiagram j).hasDiagonalTable)
    (outside : remainingKernelWeights) :
    1.5752 < sharpCoefficient ∧ sharpCoefficient < 1.5766 ∧
    (∀ᶠ n : ℕ in atTop, (n : ℝ) + 1.5752 * Real.sqrt n < extremalEdges n) ∧
    (∀ n : ℕ, 1 ≤ n → (extremalEdges n : ℝ) < n + 1.5766 * Real.sqrt n) := by
  have lower := Short.coefficient_gt_15752 cover
  have upper := (coefficient_bound_of_remaining_kernel_weights diagonal outside).2
  exact ⟨lower, upper, prescribed_order_of_coefficient_bounds lower upper⟩

end
end DistinctCycleLengths.CurrentPaper
