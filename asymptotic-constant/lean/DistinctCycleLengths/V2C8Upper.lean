module
public import DistinctCycleLengths.V2ExplicitKernels
public import DistinctCycleLengths.V2DiagonalDiagrams

/-! Section 7.2 with the 36 explicit kernel mixtures discharged. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Mesh SimpleGraph RigidApex
noncomputable section

/-- The 36 exceptional metric tables carry checked two-state labels. -/
def explicitKernel (i : Fin 36) : KernelDiagram := (Kernels.explicitRows[i].2).val

theorem explicitKernel_paid (i : Fin 36) : (explicitKernel i).paid :=
  (Kernels.explicitRows[i].2).property

/-- The remaining catalogue consists of the diagonal rows. On each
other irreducible simple graph the required input is the CKPT10
cycle-entropy inequality at 3398/1557. -/
theorem coefficient_bound_of_diagonal_rows_and_kernel_weights
    (diagonal_paid : ∀ j, (Kernels.diagonalDiagram j).paid)
    (outside : ∀ {W : Type} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      VertexConnectivity H 3 → ThreeCut.NoThreeCut H →
      (∀ i, ¬(explicitKernel i).represents (ends H)) →
      (∀ j, ¬(Kernels.diagonalDiagram j).represents (ends H)) →
      (numberedKernel (ends H)).hasEntropyWeights) :
    sharpCoefficient < 1.57659245849 ∧ sharpCoefficient < 1.5766 :=
  coefficient_bound_of_catalogue_and_entropy explicitKernel Kernels.diagonalDiagram explicitKernel_paid
    diagonal_paid outside

end
end DistinctCycleLengths.V2.TwoState.Hull
