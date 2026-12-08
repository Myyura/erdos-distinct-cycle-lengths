module
public import DistinctCycleLengths.V2KernelLongRimReduction
public import DistinctCycleLengths.V2KernelThreeEdgeCharacters

/-! Select a surviving arm at either end of an actual deleted edge.
Their two coordinates can be distinguished on the child's cycle space. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.LongRim
open Finset SimpleGraph RigidApex Mesh Mesh.Subdivision Mesh.EarCount Deletion TwoTrees
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj]

private theorem arms (rigid : VertexConnectivity H 3) (d : H.edgeSet) :
    ∃ f g : H.edgeSet,(ends H d).1∈f.val ∧ (ends H d).2∉f.val ∧
      (ends H d).2∈g.val ∧ (ends H d).1∉g.val := by
  let x := (ends H d).1
  let y := (ends H d).2
  have xy : H.Adj x y := by
    change s(x,y)∈H.edgeSet
    rw [show s(x,y)=d.val from d.val.out_eq]
    exact d.property
  have pick (v w : X) : ∃ t : X,H.Adj v t ∧ t≠w := by
    have deg := degree_lower H rigid v
    have card : 1<(H.neighborFinset v).card := by rw [H.card_neighborFinset_eq_degree];omega
    obtain ⟨t,ht,ne⟩ := exists_mem_ne card w
    exact ⟨t,(H.mem_neighborFinset ..).mp ht,ne⟩
  obtain ⟨t,xt,ty⟩ := pick x y
  obtain ⟨s,ys,sx⟩ := pick y x
  exact ⟨⟨s(x,t),xt⟩,⟨s(y,s),ys⟩,by simp [x],by simp [x,y,Sym2.mem_iff,Ne.symm xy.ne,Ne.symm ty],
    by simp [y],by simp [x,y,Sym2.mem_iff,xy.ne,Ne.symm sx]⟩

theorem separated_arms (rigid : VertexConnectivity H 3) (no : ThreeCut.NoThreeCut H) (d : H.edgeSet) :
    ∃ f g : H.edgeSet,f≠d ∧ g≠d ∧ (ends H d).1∈f.val ∧ (ends H d).2∈g.val ∧
      ∃ S : Finset H.edgeSet,Circulation (ends H) S ∧ d∉S ∧ f∈S ∧ g∉S := by
  obtain ⟨f,g,hx,ny,hy,nx⟩ := arms H rigid d
  have mem : ∀ v,v∈d.val ↔ v=(ends H d).1 ∨ v=(ends H d).2 := by
    intro v
    conv_lhs => rw [←d.val.out_eq]
    exact Sym2.mem_iff
  have fd : f≠d := fun eq => ny (eq ▸ (mem _).mpr (Or.inr rfl))
  have gd : g≠d := fun eq => nx (eq ▸ (mem _).mpr (Or.inl rfl))
  have fg : f≠g := fun h => nx (h ▸ hx)
  apply Exists.intro f;apply Exists.intro g
  refine ⟨fd,gd,hx,hy,distinguishing_circulation H rigid no d f g fd fg ?_⟩
  intro v
  by_cases hd : v∈d.val
  · rcases (mem _).mp hd with h|h
    · exact ⟨g.val,by simp,h ▸ nx⟩
    · exact ⟨f.val,by simp,h ▸ ny⟩
  · exact ⟨d.val,by simp,hd⟩

theorem numbered_arms (rigid : VertexConnectivity H 3) (no : ThreeCut.NoThreeCut H)
    (d : Fin (numberedKernel (ends H)).m) :
    let D := (numberedKernel (ends H)).graph
    ∃ f g : Survives d,incidence D f.val (D d).1=1 ∧ incidence D g.val (D d).2=1 ∧
      ∃ S : Finset (Survives d),Circulation (erased D d) S ∧ f∈S ∧ g∉S := by
  let ee := Fintype.equivFin H.edgeSet
  let vv := Fintype.equivFin X
  let D : Edges (Fintype.card H.edgeSet) (Fintype.card X) := fun i => onEnds vv (ends H (ee.symm i))
  obtain ⟨e,rfl⟩ := ee.surjective d
  obtain ⟨f,g,fd,gd,hx,hy,S,even,miss,hit,off⟩ := separated_arms H rigid no e
  let T := S.map ee.toEmbedding
  have normal : Circulation D T := by
    intro a
    simpa [moment,T,D,TwoTrees.onEnds] using even (a ∘ vv)
  have del : ee e∉T := by simpa [T] using miss
  let pick := T.subtype (fun j => j≠ee e)
  have keep : ∀ i∈T,i≠ee e := fun i hi eq => del (eq ▸ hi)
  have proj : pick.map (Function.Embedding.subtype _)=T := subtype_map_of_mem (p:=fun j => j≠ee e) keep
  refine ⟨⟨ee f,ee.injective.ne fd⟩,⟨ee g,ee.injective.ne gd⟩,?_,?_,pick,?_,?_,?_⟩
  · change incidence (numberedKernel (ends H)).graph (ee f) (vv (ends H (ee.symm (ee e))).1)=1
    rw [ee.symm_apply_apply]
    exact (numbered_incidence H f _).trans (ite_eq_left hx)
  · change incidence (numberedKernel (ends H)).graph (ee g) (vv (ends H (ee.symm (ee e))).2)=1
    rw [ee.symm_apply_apply]
    exact (numbered_incidence H g _).trans (ite_eq_left hy)
  · apply (mapped_even D (ee e) pick).mp
    rwa [proj]
  · simpa [pick,T] using hit
  · simpa [pick,T] using off

end
end DistinctCycleLengths.V2.TwoState.Hull.LongRim
