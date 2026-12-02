module
public import DistinctCycleLengths.RigidDeletionRun

/-! A one-edge deletion costs at most one unit of vertex connectivity.
When the resulting graph is 3-connected the surviving cycle sets and
the surviving mark give an explicit reduction. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]

theorem connectivity_erase_edge (G : SimpleGraph V) {k : ℕ}
    (hc : VertexConnectivity G (k+1)) (a b : V) :
    VertexConnectivity (G.deleteEdges {s(a,b)}) k := by
  classical
  refine ⟨by have := hc.1;omega,?_⟩
  intro r hr c col x hx y hy
  have small : (insert a (insert b r)).card < (univ : Finset V).card := by
    have := card_insert_le b r
    have := card_insert_le a (insert b r)
    rw [card_univ];have := hc.1;omega
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card small
  have hz' : z≠a ∧ z≠b ∧ z∉r := by simpa using hz
  have same (u : V) (hu : u∉r) : c u=c z := by
    have ban (t : V) (ht : t=a ∨ t=b) (ut : u≠t) (zt : z≠t) : c u=c z := by
      apply hc.2 (insert t r) (by have := card_insert_le t r;omega) c _ u
        (by simp [ut,hu]) z (by simp [zt,hz'.2.2])
      intro j hj l hl adj
      simp only [mem_insert,not_or] at hj hl
      apply col j hj.2 l hl.2 (deleteEdges_adj.mpr ⟨adj,?_⟩)
      intro eq
      have eql : s(j,l)=s(a,b) := eq
      rcases Sym2.eq_iff.mp eql with ⟨ja,lb⟩|⟨jb,la⟩
      · rcases ht with rfl|rfl <;> grind
      · rcases ht with rfl|rfl <;> grind
    by_cases ua : u=a
    · by_cases ab : a=b
      · subst b
        apply hc.2 r (by omega) c _ u hu z hz'.2.2
        intro j hj l hl adj
        apply col j hj l hl (deleteEdges_adj.mpr ⟨adj,?_⟩)
        intro eq
        have eql : s(j,l)=s(a,a) := eq
        rcases Sym2.eq_iff.mp eql with ⟨ja,la⟩|⟨ja,la⟩ <;> exact adj.ne (ja.trans la.symm)
      · exact ban b (Or.inr rfl) (ua ▸ ab) hz'.2.1
    · exact ban a (Or.inl rfl) ua hz'.1
  exact (same x hx).trans (same y hy).symm

def eraseEdge (G : SimpleGraph V) (e : G.edgeSet) := G.deleteEdges {e.val}

omit [Fintype V] in
theorem edge_survives (G : SimpleGraph V) (e : G.edgeSet) (f : Sym2 V) :
    f∈(eraseEdge G e).edgeSet ↔ f∈G.edgeSet ∧ f≠e.val := by
  simp [eraseEdge,edgeSet_deleteEdges]

def survivingLabel (G : SimpleGraph V) (e : G.edgeSet) : (eraseEdge G e).edgeSet ↪ G.edgeSet where
  toFun f := ⟨f.val,((edge_survives G e f.val).mp f.property).1⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun z : G.edgeSet => z.val) h)

theorem edge_deletion_rank (G : SimpleGraph V) (e : G.edgeSet) :
    sizeRank G ≤ sizeRank (eraseEdge G e)+1 := by
  classical
  have eq : (eraseEdge G e).edgeFinset = G.edgeFinset.erase e.val := by
    ext f
    simp only [mem_edgeFinset,edge_survives,mem_erase]
    tauto
  have mem : e.val ∈ G.edgeFinset := G.mem_edgeFinset.mpr e.property
  have less := card_erase_add_one mem
  unfold sizeRank
  rw [eq];omega

def reductionOfDeletion (F : Skeleton) (mark e : F.Edge) (ne : e≠mark)
    (rigid : VertexConnectivity (eraseEdge F.graph e) 3) : Reduction F mark := by
  let next : Skeleton := ⟨F.n,eraseEdge F.graph e,rigid⟩
  let i := survivingLabel F.graph e
  let keep : next.Edge := ⟨mark.val,(edge_survives ..).mpr ⟨mark.property,fun eq => ne (Subtype.ext eq.symm)⟩⟩
  let lift (s : next.Cycles) : F.Cycles := ⟨s.val.map i,mem_filter.mpr ⟨mem_univ _,
    cycle_embedding _ _ i (Function.Embedding.refl _) (fun _ => Or.inl rfl) (mem_filter.mp s.property).2⟩⟩
  refine ⟨e,ne,next,keep,?_,?_,⟨lift,fun _ _ h => Subtype.ext (map_injective _ (congrArg Subtype.val h))⟩,?_,?_⟩
  · have hi := edge_deletion_rank F.graph e
    change sizeRank F.graph≤sizeRank (eraseEdge F.graph e)+3
    omega
  · apply Finset.sup_le
    intro v _
    exact ((eraseEdge F.graph e).degree_le_of_le (show eraseEdge F.graph e≤ F.graph from
      fun _ _ adj => (deleteEdges_adj.mp adj).1)).trans (Finset.le_sup (f := fun v => F.graph.degree v) (mem_univ v))
  · intro s he
    obtain ⟨f,_,hf⟩ := mem_map.mp he
    exact ((edge_survives ..).mp f.property).2 (congrArg Subtype.val hf)
  · intro s he
    exact mem_map_of_mem i he

theorem four_connected_reduction (F : Skeleton) (hc : VertexConnectivity F.graph 4) (mark : F.Edge) :
    Nonempty (Reduction F mark) := by
  classical
  let a := mark.val.out.1
  have pos := degree_lower F.graph hc a
  have many : 1 < (F.graph.incidenceFinset a).card := by rw [F.graph.card_incidenceFinset_eq_degree];omega
  obtain ⟨z,hz,ne⟩ := exists_mem_notMem_of_card_lt_card (s := {mark.val}) (t := F.graph.incidenceFinset a) (by simpa using many)
  let e : F.Edge := ⟨z,F.graph.mem_edgeFinset.mp (F.graph.incidenceFinset_subset a hz)⟩
  have diff : e≠mark := fun eq => ne (mem_singleton.mpr (congrArg Subtype.val eq))
  have d := connectivity_erase_edge F.graph hc z.out.1 z.out.2
  rw [show s(z.out.1,z.out.2)=z from z.out_eq] at d
  exact ⟨reductionOfDeletion F mark e diff d⟩

end DistinctCycleLengths.RigidApex
