module
public import DistinctCycleLengths.V2C8DenseRank
public import DistinctCycleLengths.V2KernelAllBlockReserve

/-! Rank induction on actual irreducible kernels. An edge deletion is
only two-connected. Its physical two-sum tree and the three-edge cuts
of the rigid nodes are covered by the block reserve induction. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset SimpleGraph RigidApex ThreeCut Mesh.EarCount Structure
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

omit [DecidableEq W] in
theorem biconnected_ends_of_connectivity (conn : VertexConnectivity G 2) :
    BiconnectedOn (ends G) univ univ := by
  intro z
  let T := z.toFinset
  have ht : T.card < 2 := by cases z <;> simp [T]
  have alive_iff (x : W) : alive z x ↔ x∉T := by cases z <;> simp [T,alive]
  have enough := conn.1
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card (s:=T) (t:=univ) (by rw [card_univ];omega)
  refine ⟨⟨x,mem_univ _,(alive_iff x).mpr hx⟩,?_⟩
  intro c agree x hx y hy
  apply conn.2 T ht c _ x ((alive_iff x).mp hx.2) y ((alive_iff y).mp hy.2)
  intro u hu v hv uv
  let e : G.edgeSet := ⟨s(u,v),uv⟩
  have pair : s((ends G e).1,(ends G e).2)=s(u,v) := e.val.out_eq
  rcases Sym2.eq_iff.mp pair with ⟨a,b⟩|⟨a,b⟩
  · exact (a ▸ b ▸ agree e (mem_univ _) ⟨mem_univ _,(alive_iff _).mpr (a ▸ hu)⟩
      ⟨mem_univ _,(alive_iff _).mpr (b ▸ hv)⟩)
  · exact (a ▸ b ▸ (agree e (mem_univ _) ⟨mem_univ _,(alive_iff _).mpr (a ▸ hv)⟩
      ⟨mem_univ _,(alive_iff _).mpr (b ▸ hu)⟩).symm)

omit [DecidableRel G.Adj] in
theorem simple_deletion_block_stage (conn : VertexConnectivity G 3) (e : G.edgeSet) :
    BlockStage (ends (eraseEdge G e)) := by
  let H := eraseEdge G e
  have h := connectivity_erase_edge G (k:=2) conn e.val.out.1 e.val.out.2
  rw [show s(e.val.out.1,e.val.out.2)=e.val from e.val.out_eq] at h
  have noLoop (f : H.edgeSet) : (ends H f).1≠(ends H f).2 := by
    have adj : H.Adj (ends H f).1 (ends H f).2 := by
      change s((ends H f).1,(ends H f).2)∈H.edgeSet
      rw [show s((ends H f).1,(ends H f).2)=f.val from f.val.out_eq]
      exact f.property
    exact adj.ne
  exact biconnected_block_stage _ noLoop (biconnected_ends_of_connectivity H h) (Or.inr (by have := conn.1;omega))

def SparseStrongSources : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj],
    VertexConnectivity H 3 → NoThreeCut H →
    (∀ i,¬(explicitKernel i).represents (ends H)) →
    (∀ j,¬(Kernels.diagonalDiagram j).represents (ends H)) →
    Fintype.card H.edgeSet < 3*(Fintype.card X-1) →
    HasReserve (ends H) (strongCredit (ends H))

def SparseInductionStep : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj],
    VertexConnectivity H 3 → NoThreeCut H →
    (∀ i,¬(explicitKernel i).represents (ends H)) →
    (∀ j,¬(Kernels.diagonalDiagram j).represents (ends H)) →
    Fintype.card H.edgeSet < 3*(Fintype.card X-1) →
    KernelLeaves (sizeRank H-1) → HasReserve (ends H) (strongCredit (ends H))

theorem strong_rank_reduction_step (finite : CatalogueBaseline) (base : SparseInductionStep)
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
    have gap : 0<r := by have := rigid_excess_nonneg H rigid;rw [rigid_excess H rigid] at this;omega
    have leaves : KernelLeaves (r-1) := by
      intro Y _ _ J _ jc jcCut le
      by_cases exp : ∃ i,(explicitKernel i).represents (ends J)
      · obtain ⟨i,⟨iso⟩⟩ := exp
        exact Or.inr ⟨catalogue_defect J jc _ (explicit_density_gap i) iso,reserve_transport iso (finite.1 i)⟩
      by_cases diag : ∃ i,(Kernels.diagonalDiagram i).represents (ends J)
      · obtain ⟨i,⟨iso⟩⟩ := diag
        exact Or.inr ⟨catalogue_defect J jc _ (diagonal_density_gap i) iso,reserve_transport iso (finite.2 i)⟩
      exact Or.inl (ih _ (by omega) J rfl jc jcCut (not_exists.mp exp) (not_exists.mp diag))
    by_cases sparse : Fintype.card H.edgeSet < 3*(Fintype.card X-1)
    · exact base H rigid cut miss miss' sparse (rank ▸ leaves)
    have dense := le_of_not_gt sparse
    apply simple_dense_from_odd H rigid dense
    intro e
    have drop := erase_card H e
    have hr := rank_eq_cast H rigid
    simp only [RigidApex.rank,edgeFinset_card] at hr
    have enough := rigid.1
    have stage := simple_deletion_block_stage H rigid e
    have lim : excessRank (ends (eraseEdge H e))+2≤((r-1:ℕ):ℤ) := by unfold excessRank;omega
    exact (stage.2 (r-1) lim leaves).resolve_right (fun pair => by
      have debt := pair.1
      rw [simpleDefect_ends] at debt
      unfold densityDefect at debt
      omega)

theorem strong_rank_reduction_of_sparse (finite : CatalogueBaseline) (base : SparseStrongSources)
    (conn : VertexConnectivity G 3) (no : NoThreeCut G)
    (off : ∀ i,¬(explicitKernel i).represents (ends G))
    (other : ∀ j,¬(Kernels.diagonalDiagram j).represents (ends G)) :
    HasReserve (ends G) (strongCredit (ends G)) :=
  strong_rank_reduction_step G finite (by
    intro X _ _ H _ rigid cut miss miss' sparse _
    exact base H rigid cut miss miss' sparse)
    conn no off other

/-- Every dense irreducible kernel is eliminated by rank descent, even
when individual edge deletions lose three-connectivity. -/
theorem off_catalogue_entropy_of_sparse (finite : CatalogueBaseline) (base : SparseStrongSources) :
    OffCatalogueEntropy := by
  intro X _ _ H _ conn cut off other
  obtain ⟨iso⟩ := numbered_represents (ends H)
  apply entropy_of_strong_reserve
  rw [credit_relabelling iso]
  exact reserve_transport iso.symm (strong_rank_reduction_of_sparse H finite base conn cut off other)

end
end DistinctCycleLengths.V2.TwoState.Hull
