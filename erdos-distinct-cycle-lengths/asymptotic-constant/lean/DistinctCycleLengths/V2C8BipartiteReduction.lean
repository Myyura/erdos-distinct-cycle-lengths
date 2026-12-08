module
public import DistinctCycleLengths.V2BipartiteKernel
public import DistinctCycleLengths.V2C8WheelReduction

/-! Reduce the remaining high-rank entropy hypothesis using the rectangle
design on complete bipartite graphs. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open RigidApex SimpleGraph
noncomputable section

/-- A labelled presentation of a complete bipartite graph in which each
edge belongs to at least 512 rectangles. -/
def largeBiclique {E V : Type} (g : E → V × V) : Prop :=
  ∃ a b : ℕ, 512 ≤ (a-1)*(b-1) ∧
    Nonempty (Relabelling (Bipartite.graph (Fin a) (Fin b)) g)

theorem largeBiclique_paid {E V : Type} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V] {g : E → V × V} (h : largeBiclique g) :
    Coverage g stateMass kernelPaying := by
  obtain ⟨a,b,hd,⟨iso⟩⟩ := h
  exact iso.coverage (Bipartite.complete_bipartite_payment (A := Fin a) (B := Fin b) (by simpa using hd))

theorem coefficient_bound_of_remaining_nonbiclique_weights
    (tables : ∀ j : Fin 8000, ¬ verifiedDiagonal j →
      (Kernels.diagonalDiagram j).hasDiagonalTable)
    (outside : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      VertexConnectivity H 3 → ThreeCut.NoThreeCut H →
      (∀ i, ¬(explicitKernel i).represents (ends H)) →
      (∀ j, ¬(Kernels.diagonalDiagram j).represents (ends H)) →
      ¬ wheelOrClique (ends H) → ¬ largeBiclique (ends H) →
      (numberedKernel (ends H)).hasEntropyWeights) :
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
  by_cases bip : largeBiclique (ends H)
  · exact largeBiclique_paid bip
  obtain ⟨iso⟩ := numbered_represents (ends H)
  exact iso.coverage (KernelDiagram.paid_of_entropy
    (outside H conn cut (not_exists.mp first) (not_exists.mp rest) known bip))

end
end DistinctCycleLengths.V2.TwoState.Hull
