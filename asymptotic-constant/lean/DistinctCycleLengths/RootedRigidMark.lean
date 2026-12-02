module
public import DistinctCycleLengths.RigidCount
public import DistinctCycleLengths.NetworkRootCount

/-! A rigid skeleton with its parent edge marked. Transport of its
cycles to the marked closure of the unexpanded node preserves the
parent edge and every child-edge choice. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.NetworkBudget
open Finset Mesh Mesh.EarCount Mesh.Subdivision RigidApex TwoTrees
open scoped Classical
variable {d n : ℕ} {K : Edges d n} {u v : Fin n}

structure MarkedRigid (K : Edges d n) (u v : Fin n) where
  F : Skeleton
  edge : F.Edge ≃ Fin (d+1)
  vertex : Fin F.n ≃ Fin n
  incidence : ∀ e,SameEnds (onEnds vertex (ends F.graph e)) (addClosingEdge K u v (edge e))

namespace MarkedRigid
variable (D : MarkedRigid K u v)
def mark := D.edge.symm 0
def child (i : Fin d) := D.edge.symm i.succ

theorem parent_ne_child (i : Fin d) : D.mark ≠ D.child i :=
  D.edge.symm.injective.ne (Fin.succ_ne_zero _).symm

theorem rank_eq : sizeRank D.F.graph = d+1+1-n := by
  have h := Fintype.card_congr D.edge
  rw [←D.F.graph.edgeFinset_card,Fintype.card_fin] at h
  have y := Fintype.card_congr D.vertex
  simp only [Fintype.card_fin] at y
  simp [sizeRank,h,y]

theorem apex_positive : 1≤apexNumber D.F.graph := by
  have := (max_degree_data D.F.graph D.F.rigid).2.1
  unfold apexNumber
  omega

theorem pair_two (A : DeletionInputs) {e f : D.F.Edge} (diff : e≠f) :
    2≤(cyclePairs (ends D.F.graph) e f).card := by
  obtain ⟨dm,sup,_⟩ := max_degree_data D.F.graph D.F.rigid
  by_cases dis : disjointEdges D.F.graph e f
  · exact (show 2≤sizeRank D.F.graph-1 by omega).trans (A.disjoint D.F e f dis)
  · unfold disjointEdges at dis
    push Not at dis
    obtain ⟨z,eh,fh⟩ := dis
    obtain ⟨i,rfl⟩ := realize_spoke D.F.graph e eh
    obtain ⟨j,rfl⟩ := realize_spoke D.F.graph f fh
    have bound := adjacent_actual D.F.rigid z i j (fun h => diff (h ▸ rfl))
    have d := rank_ge_degree D.F.graph D.F.rigid z
    omega

theorem marked_two (A : DeletionInputs) : 2≤(markedCycles D.F.graph D.mark).card := by
  have ncard := Fintype.card_congr D.edge
  rw [← D.F.graph.edgeFinset_card,Fintype.card_fin] at ncard
  obtain ⟨lo,hi,_⟩ := max_degree_data D.F.graph D.F.rigid
  have big : 3≤sizeRank D.F.graph := lo.trans hi
  unfold sizeRank at big
  have pos : 0<d := by omega
  let i : Fin d := ⟨0,pos⟩
  apply (D.pair_two A (D.parent_ne_child i)).trans
  apply card_le_card
  intro s hs
  simp only [cyclePairs,markedCycles,actualCycles,mem_filter,mem_univ,true_and] at hs ⊢
  exact ⟨hs.1,hs.2.1⟩

theorem marked_root_count (R : Finset (Fin d)) :
    ((actualCycles D.F.graph).filter (fun s => D.mark∈s ∧ ∀ i∈R,D.child i∈s)).card ≤ (markedRoot K u v R).card := by
  let family := (actualCycles D.F.graph).filter (fun s => D.mark∈s ∧ ∀ i∈R,D.child i∈s)
  let f (s : ↥family) := s.val.map D.edge.toEmbedding
  have mem (s : ↥family) : f s ∈ markedRoot K u v R := by
    obtain ⟨src,root,children⟩ := mem_filter.mp s.property
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cycle_embedding _ _ D.edge.toEmbedding D.vertex.toEmbedding D.incidence (mem_filter.mp src).2⟩,?_,?_⟩
    · simpa [f,mark] using mem_map_of_mem D.edge.toEmbedding root
    · intro i hi
      simpa [f,child] using mem_map_of_mem D.edge.toEmbedding (children i hi)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective
    (fun s : ↥family => (⟨f s,mem s⟩ : ↥(markedRoot K u v R)))
    (fun _ _ eq => Subtype.ext (map_injective D.edge.toEmbedding (congrArg Subtype.val eq)))

theorem count_expanded {B W : Fin d → Type*} [∀ i,Fintype (B i)] [∀ i,DecidableEq (W i)]
    (N : (i : Fin d) → B i → External (W i) × External (W i)) (ne : u≠v)
    (w : Fin d→ℕ) (supply : ∀ i,w i+1 ≤ (terminalPaths N i).card) :
    (markedCycles D.F.graph D.mark).card+
      (∑ i,(cyclePairs (ends D.F.graph) D.mark (D.child i)).card*w i) ≤
      (allPaths (expand K N) (.inl u) (.inl v)).card := by
  apply le_trans _ (root_node_path_count K u v N ne w supply)
  apply Nat.add_le_add
  · simpa [markedCycles] using D.marked_root_count ∅
  · apply sum_le_sum
    intro i _
    apply Nat.mul_le_mul_right
    apply le_trans _ (D.marked_root_count {i})
    apply card_le_card
    intro s hs
    simp only [actualCycles,cyclePairs,mem_filter,mem_univ,true_and] at hs ⊢
    exact ⟨hs.1,hs.2.1,fun j hj => (mem_singleton.mp hj).symm ▸ hs.2.2⟩

end MarkedRigid
end DistinctCycleLengths.NetworkBudget
end
