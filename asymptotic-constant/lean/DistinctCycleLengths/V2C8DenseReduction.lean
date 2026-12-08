module
public import DistinctCycleLengths.V2C8Upper
public import DistinctCycleLengths.V2KernelDenseSimple
public import DistinctCycleLengths.V2CatalogueDensityChecks

/-! An actual edge-count induction removes robust dense kernels from
the remaining structural input to the C8 bound. Every deleted child
also lies outside the finite catalogue, verified from its order and size. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset SimpleGraph RigidApex ThreeCut
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem explicit_density_gap (i : Fin 36) :
    (explicitKernel i).m+1 < 3*((explicitKernel i).n-1) := by
  have all : ∀ j : Fin 36,(explicitKernel j).m+1 < 3*((explicitKernel j).n-1) := by decide +kernel
  exact all i

theorem diagonal_density_gap (j : Fin 8000) :
    (Kernels.diagonalDiagram j).m+1 < 3*((Kernels.diagonalDiagram j).n-1) := by
  have bit := Kernels.densityRowPass (j.val/100) (j.val%100) (by omega) (by omega)
  simpa only [Kernels.diagonalDiagram,Kernels.kernelFromPacked,Kernels.packedDigit,
    Kernels.diagonalPackedRow,Kernels.densityDigitTest,decide_eq_true_eq,Nat.add_one_sub_one] using bit

/-- The remaining simple kernels are sparse, or one concrete edge
deletion fails a three-connectivity or a proper three-edge-cut test. -/
def DenseBoundaryEntropy : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    VertexConnectivity H 3 → NoThreeCut H →
    (∀ i,¬(explicitKernel i).represents (ends H)) →
    (∀ j,¬(Kernels.diagonalDiagram j).represents (ends H)) →
    (Fintype.card H.edgeSet < 3*(Fintype.card W-1) ∨ ¬RobustDeletions H) →
    (numberedKernel (ends H)).hasEntropyWeights

theorem off_catalogue_entropy_of_dense_boundary (base : DenseBoundaryEntropy) : OffCatalogueEntropy := by
  intro W _ _ H _ conn cut off other
  suffices all : ∀ m : ℕ, ∀ (G : SimpleGraph W) [DecidableRel G.Adj], Fintype.card G.edgeSet=m →
      VertexConnectivity G 3 → NoThreeCut G →
      (∀ i,¬(explicitKernel i).represents (ends G)) →
      (∀ j,¬(Kernels.diagonalDiagram j).represents (ends G)) → BareWeights (ends G) by
    obtain ⟨iso⟩ := numbered_represents (ends H)
    exact (bare_numbered_iff _).mp (bare_relabelling iso.symm (all _ H rfl conn cut off other))
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ count rigid no miss miss'
    by_cases boundary : Fintype.card G.edgeSet < 3*(Fintype.card W-1) ∨ ¬RobustDeletions G
    · obtain ⟨iso⟩ := numbered_represents (ends G)
      exact bare_relabelling iso ((bare_numbered_iff _).mpr (base G rigid no miss miss' boundary))
    · push Not at boundary
      obtain ⟨dense,robust⟩ := boundary
      apply simple_dense_step G rigid dense
      intro e
      have drop := erase_card G e
      have gap (d : KernelDiagram) (bound : d.m+1 < 3*(d.n-1)) :
          ¬d.represents (ends (eraseEdge G e)) := by
        rintro ⟨iso⟩
        have edges := Fintype.card_congr iso.edge
        have verts := Fintype.card_congr iso.vert
        simp only [Fintype.card_fin] at edges verts
        omega
      exact ih _ (by omega) _ rfl (robust e).1 (robust e).2
        (fun i => gap _ (explicit_density_gap i)) (fun j => gap _ (diagonal_density_gap j))

end
end DistinctCycleLengths.V2.TwoState.Hull
