module
public import DistinctCycleLengths.RigidK4Seed

/-! An unconditionally removable edge outside any prescribed edge of a
simple 3-connected graph on more than four vertices. The last BG ear
provides the subdivision of the graph after actual edge deletion. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open SimpleGraph Mesh.Subdivision
open scoped Classical

theorem LinkModel.proper_of_smaller_core {F : Skeleton} (M : LinkModel F)
    (small : Fintype.card M.verts<F.n) : ¬Function.Surjective M.edge := by
  intro cover
  have old : Function.Surjective (fun t : M.verts => M.vertex (.inl t)) := by
    intro x
    obtain ⟨(t|⟨i,k⟩),eq⟩ := M.full_vertices cover x
    · exact ⟨t,eq⟩
    · have z := M.full_short cover i
      have h := k.isLt;omega
  have h := Fintype.card_le_of_surjective _ old
  rw [Fintype.card_fin] at h
  omega

theorem marked_k4_subdivision (F : Skeleton) (mark : F.Edge) :
    ∃ M : LinkModel F, Fintype.card M.verts=4 ∧
      (∀ x y : M.verts,x≠y → (underlying M.graph).Adj x y) ∧ mark∈Set.range M.edge := by
  obtain ⟨T⟩ := exists_marked_tripod F mark
  obtain ⟨C⟩ := T.exists_cross
  exact ⟨C.model,C.order,C.complete,C.contains_mark⟩

theorem removable_avoiding (F : Skeleton) (mark : F.Edge) (large : 4<F.n) :
    ∃ e : F.Edge,e≠mark ∧ Removable F e := by
  obtain ⟨M,card,_,hit⟩ := marked_k4_subdivision F mark
  exact M.removable_outside_mark mark hit (M.proper_of_smaller_core (card ▸ large))

theorem two_removable_edges : TwoRemovableEdges := by
  intro F large
  let v : Fin F.n := ⟨0,by omega⟩
  have adj : Nonempty (F.graph.neighborSet v) := Fintype.card_pos_iff.mp (by
    rw [F.graph.card_neighborSet_eq_degree];have := degree_lower F.graph F.rigid v;omega)
  obtain ⟨x,hx⟩ := adj
  let mark : F.Edge := ⟨s(v,x),hx⟩
  obtain ⟨e,_,he⟩ := removable_avoiding F mark (by omega)
  obtain ⟨f,ne,hf⟩ := removable_avoiding F e (by omega)
  exact ⟨e,f,Ne.symm ne,he,hf⟩

theorem reduction_avoiding (F : Skeleton) (mark : F.Edge) (large : 7≤apexNumber F.graph) :
    Nonempty (Reduction F mark) := by
  obtain ⟨e,ne,⟨D⟩⟩ := removable_avoiding F mark (lt_of_lt_of_le (by decide) (order_of_apex F large))
  exact ⟨D.reduction mark ne⟩

theorem deletionInputs_of_pair_bound (pairs : IndependentPairBound) : DeletionInputs :=
  ⟨pairs,reduction_avoiding⟩

end DistinctCycleLengths.RigidApex
