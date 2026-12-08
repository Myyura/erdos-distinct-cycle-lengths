module
public import DistinctCycleLengths.V2C8DenseReduction
public import DistinctCycleLengths.V2KernelDenseConstituents

/-! A rank induction handles all dense parents with three-connected
single-edge deletions, including deletions with proper three-edge cuts.
The finite inputs here are baseline entropy sources, a different
requirement from the catalogue's metric C8 payments. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset SimpleGraph RigidApex ThreeCut
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
def RigidDeletions : Prop := ∀ e : G.edgeSet,VertexConnectivity (eraseEdge G e) 3

omit [DecidableEq W] [DecidableRel G.Adj] in
theorem four_rigid_deletions (conn : VertexConnectivity G 4) : RigidDeletions G := by
  intro e
  have actual := connectivity_erase_edge G (k:=3) conn e.val.out.1 e.val.out.2
  rwa [show s(e.val.out.1,e.val.out.2)=e.val from e.val.out_eq] at actual

omit [DecidableEq W] in
theorem catalogue_defect (rigid : VertexConnectivity G 3) (d : KernelDiagram)
    (small : d.m+1<3*(d.n-1)) (iso : Relabelling d.graph (ends G)) : 2≤densityDefect (ends G) := by
  have edges := Fintype.card_congr iso.edge
  have verts := Fintype.card_congr iso.vert
  simp only [Fintype.card_fin] at edges verts
  have enough := rigid.1
  unfold densityDefect
  omega

/-- Finite witnesses may use their baseline reserve, including the named
exceptional wheels. No strong score is required of those exceptions. -/
def CatalogueBaseline : Prop :=
  (∀ i : Fin 36,HasReserve (explicitKernel i).graph 0) ∧
  (∀ j : Fin 8000,HasReserve (Kernels.diagonalDiagram j).graph 0)

def RemainingStrongSources : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj],
    VertexConnectivity H 3 → NoThreeCut H →
    (∀ i,¬(explicitKernel i).represents (ends H)) →
    (∀ j,¬(Kernels.diagonalDiagram j).represents (ends H)) →
    (Fintype.card H.edgeSet < 3*(Fintype.card X-1) ∨ ¬RigidDeletions H) →
    HasReserve (ends H) (strongCredit (ends H))

theorem strong_rank_reduction (finite : CatalogueBaseline) (base : RemainingStrongSources)
    (conn : VertexConnectivity G 3) (no : NoThreeCut G)
    (off : ∀ i,¬(explicitKernel i).represents (ends G))
    (other : ∀ j,¬(Kernels.diagonalDiagram j).represents (ends G)) :
    HasReserve (ends G) (strongCredit (ends G)) := by
  suffices all : ∀ r : ℕ, ∀ {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X)
      [DecidableRel H.Adj], sizeRank H=r → VertexConnectivity H 3 → NoThreeCut H →
      (∀ i,¬(explicitKernel i).represents (ends H)) →
      (∀ j,¬(Kernels.diagonalDiagram j).represents (ends H)) →
      HasReserve (ends H) (strongCredit (ends H)) by
    exact all _ G rfl conn no off other
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro X _ _ H _ rank rigid cut miss miss'
    by_cases boundary : Fintype.card H.edgeSet < 3*(Fintype.card X-1) ∨ ¬RigidDeletions H
    · exact base H rigid cut miss miss' boundary
    · push Not at boundary
      obtain ⟨dense,retains⟩ := boundary
      apply simple_dense_strong H rigid dense
      intro e
      have ec := retains e
      have drop := erase_card H e
      have hr := rank_eq_cast H rigid
      have cr := rank_eq_cast _ ec
      simp only [RigidApex.rank,edgeFinset_card] at hr cr
      have smaller : sizeRank (eraseEdge H e)<r := by omega
      have witness : StrongOrBaseline (ends (eraseEdge H e)) := by
        apply three_cut_constituents _ (sizeRank (eraseEdge H e)) _ ec le_rfl
        intro Y _ _ J _ jc jcCut le
        by_cases exp : ∃ i,(explicitKernel i).represents (ends J)
        · obtain ⟨i,⟨iso⟩⟩ := exp
          exact Or.inr ⟨catalogue_defect J jc _ (explicit_density_gap i) iso,reserve_transport iso (finite.1 i)⟩
        by_cases diag : ∃ i,(Kernels.diagonalDiagram i).represents (ends J)
        · obtain ⟨i,⟨iso⟩⟩ := diag
          exact Or.inr ⟨catalogue_defect J jc _ (diagonal_density_gap i) iso,reserve_transport iso (finite.2 i)⟩
        exact Or.inl (ih _ (le.trans_lt smaller) J rfl jc jcCut (not_exists.mp exp) (not_exists.mp diag))
      refine witness.resolve_right (fun pair => ?_)
      have bad := pair.1
      have enough := rigid.1
      unfold densityDefect at bad
      omega

theorem off_catalogue_entropy_of_sparse_or_nonrigid_deletion
    (finite : CatalogueBaseline) (base : RemainingStrongSources) : OffCatalogueEntropy := by
  intro X _ _ H _ conn cut off other
  obtain ⟨iso⟩ := numbered_represents (ends H)
  apply entropy_of_strong_reserve
  rw [credit_relabelling iso]
  exact reserve_transport iso.symm (strong_rank_reduction H finite base conn cut off other)

end
end DistinctCycleLengths.V2.TwoState.Hull
