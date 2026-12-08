module
public import DistinctCycleLengths.V2C8Upper
import DistinctCycleLengths.V2C8AllRaw
import DistinctCycleLengths.V2C8RawPayment

/-! All diagonal and exceptional graphs of the finite catalogue carry
a physical two-state payment. The remaining structural input concerns kernels
outside this catalogue. -/
public section
namespace DistinctCycleLengths.V2.TwoState.Hull

theorem all_diagonal_paid (i : Fin 8000) : (Kernels.diagonalDiagram i).paid := by
  obtain ⟨d,weights,checked⟩ := V2C8Raw.every_row i
  exact Kernels.DiagonalScalar.check_sound checked

theorem finite_catalogue_paid :
    (∀ i : Fin 36, (explicitKernel i).paid) ∧
    (∀ j : Fin 8000, (Kernels.diagonalDiagram j).paid) :=
  ⟨explicitKernel_paid,all_diagonal_paid⟩

theorem coefficient_bound_of_off_catalogue_entropy (outside : OffCatalogueEntropy) :
    sharpCoefficient < 1.57659245849 ∧ sharpCoefficient < 1.5766 :=
  coefficient_bound_of_catalogue_and_entropy explicitKernel Kernels.diagonalDiagram
    explicitKernel_paid all_diagonal_paid outside

end DistinctCycleLengths.V2.TwoState.Hull
