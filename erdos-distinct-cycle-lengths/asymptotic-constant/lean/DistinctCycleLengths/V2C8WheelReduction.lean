module
public import DistinctCycleLengths.V2C8Upper
public import DistinctCycleLengths.V2SmallWheels

/-! Discharge two infinite families before using the off-catalogue
kernel entropy argument. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open RigidApex SimpleGraph
noncomputable section

/-- These presentations have explicit payments uniform in the order. -/
def wheelOrClique {E V : Type} (g : E → V × V) : Prop :=
  (∃ k : ℕ, Nonempty (Relabelling (Wheel.graph (k+3)) g)) ∨
  (∃ k : ℕ, Nonempty (Relabelling (ends (Clique.K (Fin (k+66)))) g))

theorem wheel_or_clique_payment {E V : Type} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] {g : E → V × V} (h : wheelOrClique g) :
    Coverage g stateMass kernelPaying := by
  rcases h with ⟨k,⟨L⟩⟩ | ⟨k,⟨L⟩⟩
  · exact L.coverage (Kernels.wheel_all (show 3 ≤ k+3 by omega))
  · apply L.coverage
    apply Clique.complete_payment
    rw [Fintype.card_fin]; omega

/-- Beyond the concrete finite inputs, only kernels outside the two
uniformly verified isomorphism classes require the CKPT10 weights. -/
theorem coefficient_bound_of_remaining_kernel_weights
    (tables : ∀ j : Fin 8000, ¬verifiedDiagonal j →
      (Kernels.diagonalDiagram j).hasDiagonalTable)
    (outside : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      VertexConnectivity H 3 → ThreeCut.NoThreeCut H →
      (∀ i, ¬(explicitKernel i).represents (ends H)) →
      (∀ j, ¬(Kernels.diagonalDiagram j).represents (ends H)) →
      ¬ wheelOrClique (ends H) → (numberedKernel (ends H)).hasEntropyWeights) :
    sharpCoefficient < 1.57659245849 ∧ sharpCoefficient < 1.5766 := by
  apply coefficient_bound_of_kernel_payments
  intro W _ _ H _ conn cut
  by_cases first : ∃ i, (explicitKernel i).represents (ends H)
  · obtain ⟨i,⟨iso⟩⟩ := first
    exact iso.coverage (explicitKernel_paid i)
  by_cases rest : ∃ j, (Kernels.diagonalDiagram j).represents (ends H)
  · obtain ⟨j,⟨iso⟩⟩ := rest
    by_cases checked : verifiedDiagonal j
    · exact iso.coverage (verifiedDiagonal_paid checked)
    obtain ⟨_,P,rows,valid,passed⟩ := tables j checked
    exact iso.coverage (diagonalCheck_sound _ P valid rows passed)
  by_cases known : wheelOrClique (ends H)
  · exact wheel_or_clique_payment known
  obtain ⟨iso⟩ := numbered_represents (ends H)
  exact iso.coverage (KernelDiagram.paid_of_entropy
    (outside H conn cut (not_exists.mp first) (not_exists.mp rest) known))

end
end DistinctCycleLengths.V2.TwoState.Hull
