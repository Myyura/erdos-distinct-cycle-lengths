module
public import Mathlib.Order.Interval.Finset.Fin
public import DistinctCycleLengths.V2ExplicitKernels
public import DistinctCycleLengths.V2DiagonalPrefix
public import DistinctCycleLengths.V2DiagonalPaid0201
public import DistinctCycleLengths.V2DiagonalPaid2877

/-! Section 7.2 with the 36 explicit kernel mixtures discharged. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Mesh SimpleGraph RigidApex
noncomputable section

/-- The 36 exceptional metric tables carry checked two-state labels. -/
def explicitKernel (i : Fin 36) : KernelDiagram := (Kernels.explicitRows[i].2).val

theorem explicitKernel_paid (i : Fin 36) : (explicitKernel i).paid :=
  (Kernels.explicitRows[i].2).property

/-- The bounded-rank prefix and the two otherwise uncovered small wheels. -/
def verifiedDiagonal (j : Fin 8000) : Prop :=
  j.val < Kernels.diagonalCheckedCount ∨ j = 194 ∨ j = 2870

theorem verifiedDiagonal_paid {j : Fin 8000} (h : verifiedDiagonal j) :
    (Kernels.diagonalDiagram j).paid := by
  rcases h with small | rfl | rfl
  · exact Kernels.diagonalPrefixPaid j small
  · exact Kernels.diagonalPaid201
  · exact Kernels.diagonalPaid2877

def remainingDiagonals : Finset (Fin 8000) := by
  classical exact Finset.univ.filter fun j => ¬verifiedDiagonal j

theorem remainingDiagonals_card :
    remainingDiagonals.card = (8000 - Kernels.diagonalCheckedCount) - 2 := by
  classical
  let start : Fin 8000 := ⟨Kernels.diagonalCheckedCount, by decide +kernel⟩
  have split : remainingDiagonals = ((Finset.Ici start).erase 194).erase 2870 := by
    ext j
    simp only [remainingDiagonals,Finset.mem_filter,Finset.mem_univ,true_and,verifiedDiagonal,
      not_or,not_lt,Finset.mem_erase,Finset.mem_Ici]
    change (_ ∧ _ ∧ _) ↔ _ ∧ _ ∧ Kernels.diagonalCheckedCount ≤ j.val
    tauto
  have first : (194:Fin 8000) ∈ Finset.Ici start := Finset.mem_Ici.mpr (by
    change Kernels.diagonalCheckedCount ≤ 194; decide +kernel)
  have second : (2870:Fin 8000) ∈ (Finset.Ici start).erase 194 := Finset.mem_erase.mpr
    ⟨by decide,Finset.mem_Ici.mpr (by change Kernels.diagonalCheckedCount ≤ 2870; decide +kernel)⟩
  rw [split,Finset.card_erase_of_mem second,Finset.card_erase_of_mem first,Fin.card_Ici]
  change (8000 - Kernels.diagonalCheckedCount - 1 - 1) = _
  omega

/-- The complement of the original prefix and the two wheel rows has 7,945 elements.
The full scalar certificate for these rows is in `V2C8FullCatalogue`. -/
theorem remainingDiagonals_card_value : remainingDiagonals.card = 7945 := by
  rw [remainingDiagonals_card]; rfl

/-- The structural input applies to the complement of the concrete
catalogue of 8,036 graphs, up to edge and vertex relabelling. -/
def OffCatalogueEntropy : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    VertexConnectivity H 3 → ThreeCut.NoThreeCut H →
    (∀ i, ¬(explicitKernel i).represents (ends H)) →
    (∀ j, ¬(Kernels.diagonalDiagram j).represents (ends H)) →
    (numberedKernel (ends H)).hasEntropyWeights

/-- The remaining catalogue rows have separate metric labels. The
off-catalogue input is the CKPT10 entropy inequality at 3398/1557. -/
theorem coefficient_bound_of_diagonal_rows_and_kernel_weights
    (diagonal_paid : ∀ j : Fin 8000, ¬verifiedDiagonal j →
      (Kernels.diagonalDiagram j).paid)
    (outside : OffCatalogueEntropy) :
    sharpCoefficient < 1.57659245849 ∧ sharpCoefficient < 1.5766 := by
  apply coefficient_bound_of_catalogue_and_entropy explicitKernel Kernels.diagonalDiagram
    explicitKernel_paid _ outside
  intro j
  by_cases h : verifiedDiagonal j
  · exact verifiedDiagonal_paid h
  · exact diagonal_paid j h

/-- A rational interpolation table on indexed physical cycles. The
checker validates actual cycle walks, distinct edge sets, both
unit-load equations, the common slope, and the expected intercept. -/
def KernelDiagram.hasDiagonalTable (d : KernelDiagram) : Prop :=
  ∃ (k : ℕ) (palette : ℕ → QR) (rows : Fin k → KRow d.m d.n),
    (∀ a, Usable (pairOf (palette a))) ∧ diagonalCheck d.graph palette rows = true

theorem coefficient_bound_of_diagonal_checks_and_kernel_weights
    (tables : ∀ j : Fin 8000, ¬verifiedDiagonal j →
      (Kernels.diagonalDiagram j).hasDiagonalTable)
    (outside : OffCatalogueEntropy) :
    sharpCoefficient < 1.57659245849 ∧ sharpCoefficient < 1.5766 := by
  apply coefficient_bound_of_diagonal_rows_and_kernel_weights _ outside
  intro j hj
  obtain ⟨_,palette,rows,usable,checked⟩ := tables j hj
  exact diagonalCheck_sound _ palette usable rows checked

end
end DistinctCycleLengths.V2.TwoState.Hull
