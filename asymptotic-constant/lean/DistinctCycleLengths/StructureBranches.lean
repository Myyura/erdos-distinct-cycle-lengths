module
public import DistinctCycleLengths.StructureCentroid

/-! The components of a tree around a vertex partition all other vertices.
Edges avoiding the centre stay inside a unique branch. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] (T : SimpleGraph V) (tree : T.IsTree)

omit [Fintype V] in
private theorem clean_adj {c w a b : V} (ha : a ≠ c) (hb : b ≠ c) (ab : T.Adj a b) :
    (T.deleteEdges {s(c,w)}).Adj a b := by
  rw [deleteEdges_adj]
  refine ⟨ab,?_⟩
  rintro (eq : s(a,b)=s(c,w))
  rcases Sym2.eq_iff.mp eq with h|h
  · exact ha h.1
  · exact hb h.2

include tree in
theorem branch_unique {c x : V} (ne : x ≠ c) :
    ∃! w, T.Adj c w ∧ x ∈ farBranch T c w := by
  classical
  obtain ⟨p,hp⟩ := tree.connected.exists_isPath c x
  obtain ⟨j,cj,tail,rfl⟩ := Walk.exists_eq_cons_of_ne ne.symm p
  have avoids := ((Walk.cons_isPath_iff _ _).mp hp).2
  have remain (w : V) : (T.deleteEdges {s(c,w)}).Reachable j x := by
    refine ⟨tail.toDeleteEdges _ ?_⟩
    intro e he equal
    have eq : e = s(c,w) := equal
    exact avoids (tail.fst_mem_support_of_mem_edges (eq ▸ he))
  refine ⟨j,⟨cj,mem_filter.mpr ⟨mem_univ _,remain j⟩⟩,?_⟩
  intro w info
  by_contra neq
  have iw : (T.deleteEdges {s(c,w)}).Reachable w x := (mem_filter.mp info.2).2
  have first : (T.deleteEdges {s(c,w)}).Adj c j := by
    rw [deleteEdges_adj]
    refine ⟨cj,?_⟩
    rintro (eq : s(c,j)=s(c,w))
    rcases Sym2.eq_iff.mp eq with h|h
    · exact neq h.2.symm
    · exact cj.ne h.2.symm
  exact (isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp tree.isAcyclic info.1))
    (first.reachable.trans ((remain w).trans iw.symm))

def direction (c x : V) := if ne : x ≠ c then (branch_unique T tree ne).choose else c

theorem direction_spec {c x : V} (ne : x ≠ c) :
    T.Adj c (direction T tree c x) ∧ x ∈ farBranch T c (direction T tree c x) := by
  unfold direction
  split
  · exact (branch_unique T tree ne).choose_spec.1
  · contradiction

theorem direction_agrees {c x y : V} (hx : x ≠ c) (hy : y ≠ c) (adj : T.Adj x y) :
    direction T tree c x = direction T tree c y := by
  let w := direction T tree c x
  obtain ⟨cw,far⟩ := direction_spec T tree hx
  have reach := (mem_filter.mp far).2
  have next : y ∈ farBranch T c w := mem_filter.mpr ⟨mem_univ _,reach.trans ((clean_adj T hx hy adj).reachable)⟩
  exact (branch_unique T tree hy).unique ⟨cw,next⟩ (direction_spec T tree hy)

theorem direction_center (c : V) : direction T tree c c = c := by simp [direction]

end DistinctCycleLengths.Structure
