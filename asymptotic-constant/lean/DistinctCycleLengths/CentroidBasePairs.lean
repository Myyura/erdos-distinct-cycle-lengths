module
public import DistinctCycleLengths.CentroidRimVariations

/-! A pair containing a nonspoke has the stronger s−2a cycle bound:
at a shared end its degree is controlled in the graph with the apex deleted. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset SimpleGraph RigidApex TwoTrees
open scoped Classical
variable (F : Skeleton) (v : Fin F.n)

theorem off_vertex_degree (w : Off v) :
    F.graph.degree w.val ≤ (Deleted F.graph v).degree w+1 := by
  let Y := Deleted F.graph v
  let f : F.graph.neighborSet w.val → Option (Y.neighborSet w) := fun z =>
    if h : z.val=v then none else some ⟨⟨z.val,h⟩,z.property⟩
  have recov (z : F.graph.neighborSet w.val) : (f z).elim v (fun t => t.val.val)=z.val := by
    by_cases h : z.val=v <;> simp [f,h]
  have inj : Function.Injective f := fun x y eq => Subtype.ext ((recov x).symm.trans
    ((congrArg (fun t : Option (Y.neighborSet w) => t.elim v (fun a => a.val.val)) eq).trans (recov y)))
  have bound := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_option,F.graph.card_neighborSet_eq_degree,Y.card_neighborSet_eq_degree] at bound
  exact bound

theorem base_pair_bound (H : DeletionInputs) (max : F.graph.degree v=RigidApex.maxDegree F.graph)
    (e : (Deleted F.graph v).edgeSet) (f : ApexLabels F.graph v) (different : .inl e ≠ f) :
    sizeRank F.graph-2*apexNumber F.graph ≤ (cyclePairs (rim F v) (.inl e) f).card := by
  let i := Equiv.ofBijective _ (labels_bijective F.graph v)
  let j := vertexLabel v
  have compatible (a : F.Edge) : SameEnds (onEnds j.symm (ends F.graph a)) ((rim F v) (i.symm a)) := by
    let z := i.symm a
    have h := skeleton_incidence F.graph v z
    have ident : originalEdge F.graph v z=a := i.apply_symm_apply a
    rw [ident] at h
    have pair : s((ends F.graph a).1,(ends F.graph a).2)=a.val := a.val.out_eq
    apply Sym2.mk_eq_mk_iff.mp
    simpa [rim,onEnds,j,z] using congrArg (Sym2.map j.symm) (pair.trans h.symm)
  have map := (cycle_count_map _ _ i.symm.toEmbedding j.symm.toEmbedding compatible).2 (i (.inl e)) (i f)
  simp only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply] at map
  apply le_trans _ map
  let x := i (.inl e)
  let y := i f
  have ne : x≠y := i.injective.ne different
  have ap : 1≤apexNumber F.graph := by
    have d := rank_ge_degree F.graph F.rigid v
    rw [rank_eq_cast F.graph F.rigid,max] at d
    unfold apexNumber; omega
  by_cases dis : disjointEdges F.graph x y
  · have count := H.disjoint F x y dis
    change _ ≤ (cyclePairs _ x y).card
    omega
  · unfold disjointEdges at dis
    push Not at dis
    obtain ⟨u,xe,ye⟩ := dis
    have off : u≠v := by
      intro same
      have ve : v∈x.val := same ▸ xe
      change v∈Sym2.map Subtype.val e.val at ve
      obtain ⟨a,_,same⟩ := Sym2.mem_map.mp ve
      exact a.property same
    let z : Off v := ⟨u,off⟩
    have d1 := off_vertex_degree F v z
    have d2 := (rigid_apex_skeleton F.graph F.rigid v).2.2.1 z
    have ra := rim_apex F v max
    rw [rank_delete,rank_eq_cast F.graph F.rigid,max] at ra
    rw [rank_eq_cast F.graph F.rigid,max] at d2
    obtain ⟨a,eqe⟩ := realize_spoke F.graph x xe
    obtain ⟨b,eqf⟩ := realize_spoke F.graph y ye
    have lower := adjacent_actual (G:=F.graph) F.rigid u a b (by intro h; apply ne;rw [eqe,eqf,h])
    rw [← eqe,← eqf,rank_eq_cast F.graph F.rigid] at lower
    change F.graph.degree u ≤ (F.graph.induce (Off v)).degree z+1 at d1
    change _ ≤ (cyclePairs _ x y).card
    omega

end DistinctCycleLengths.Structure
