module
public import DistinctCycleLengths.RigidSmoothedDeletion

/-! Selecting the representative containing the marked segment when parallel
links are merged lifts every simplified cycle to a distinct original cycle. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex.SmoothedDeletion
open Finset SimpleGraph Mesh.Subdivision
open scoped Classical
variable {F : Skeleton} {e : F.Edge} (D : SmoothedDeletion F e)

def choice (i : D.links) (z : D.core.Edge) : D.links :=
  if z=D.tag i then i else (D.onto z).choose

theorem tag_choice (i : D.links) (z) : D.tag (D.choice i z)=z := by
  unfold choice;split
  next eq => exact eq.symm
  next => exact (D.onto z).choose_spec

def selectLink (i : D.links) : D.core.Edge ↪ D.links :=
  ⟨D.choice i,Function.LeftInverse.injective (D.tag_choice i)⟩

def cycleLift (i : D.links) (s : D.core.Cycles) : F.Cycles := by
  let E := D.selectLink i
  let S := s.val.map E
  have c : Cycle D.graph S := cycle_embedding _ _ E (Function.Embedding.refl _)
    (fun z => Or.inl (by simp [TwoTrees.onEnds,graph,E,selectLink,D.tag_choice])) (mem_filter.mp s.property).2
  let edge := D.edge.toEmbedding.trans (survivingLabel F.graph e)
  have ok : ∀ z,SameEnds (TwoTrees.onEnds D.vertex (segments D.graph D.inner z)) (ends F.graph (edge z)) := by
    intro z
    apply Sym2.mk_eq_mk_iff.mp
    exact (D.ends_eq z).trans (edge z).val.out_eq.symm
  exact ⟨(lift D.inner S).map edge,mem_filter.mpr ⟨mem_univ _,
    cycle_embedding _ _ edge D.vertex.toEmbedding ok ((cycle_lift_iff ..).mpr c)⟩⟩

theorem cycleLift_injective (i : D.links) : Function.Injective (D.cycleLift i) := by
  intro a b eq
  have hi := Finset.map_injective _ (congrArg Subtype.val eq)
  have hp := congrArg (project D.inner) hi
  exact Subtype.ext (Finset.map_injective _ (by simpa only [project_lift] using hp))

theorem degree_bound (i : D.links) (v : Fin D.core.n) :
    D.core.graph.degree v ≤ F.graph.degree (D.vertex (.inl v)) := by
  classical
  let A := D.core.graph.incidenceFinset v
  let v' := D.vertex (.inl v)
  let B := F.graph.incidenceFinset v'
  let key (f : ↥A) : D.core.Edge := ⟨f.val,((SimpleGraph.mem_incidenceFinset (G := D.core.graph)).mp f.property).1⟩
  let link (f : ↥A) := D.choice i (key f)
  have touched (f : ↥A) : (D.graph (link f)).1=v ∨ (D.graph (link f)).2=v := by
    have h := ((SimpleGraph.mem_incidenceFinset (G := D.core.graph)).mp f.property).2
    have z : s((D.graph (link f)).1,(D.graph (link f)).2)=f.val := by
      simp only [link,graph,D.tag_choice]
      exact (key f).val.out_eq
    rw [←z] at h
    exact (Sym2.mem_iff.mp h).imp Eq.symm Eq.symm
  let seg (f : ↥A) : Seg D.inner := ⟨link f,
    if (D.graph (link f)).1=v then 0 else Fin.last _⟩
  have mem (f : ↥A) : D.raw (seg f)∈B := by
    apply (SimpleGraph.mem_incidenceFinset (G := F.graph)).mpr
    refine ⟨((edge_survives ..).mp (D.edge (seg f)).property).1,?_⟩
    unfold raw
    rw [←D.ends_eq]
    by_cases l : (D.graph (link f)).1=v
    · apply Sym2.mem_iff.mpr (Or.inl ?_)
      simp only [seg,l,ite_true,segments,Fin.cases_zero]
      rfl
    · have r := (touched f).resolve_left l
      apply Sym2.mem_iff.mpr (Or.inr ?_)
      simp only [seg,l,ite_false,segments,Fin.lastCases_last]
      exact congrArg D.vertex (congrArg Sum.inl r.symm)
  let map (f : ↥A) : ↥B := ⟨_,mem f⟩
  have inject : Function.Injective map := by
    intro f g equal
    have eq : D.raw (seg f)=D.raw (seg g) := congrArg (fun h : ↥B => h.val) equal
    have sg := D.edge.injective (Subtype.ext eq)
    have li : link f=link g := congrArg Sigma.fst sg
    have ky := congrArg D.tag li
    simp only [link,D.tag_choice] at ky
    exact Subtype.ext (congrArg (fun z : D.core.Edge => z.val) ky)
  simpa [A,B,v'] using Fintype.card_le_of_injective map inject

def reduction (mark : F.Edge) (ne : e≠mark) : Reduction F mark := by
  let m : (eraseEdge F.graph e).edgeSet := ⟨mark.val,(edge_survives ..).mpr ⟨mark.property,fun eq => ne (Subtype.ext eq.symm)⟩⟩
  let s := D.edge.symm m
  let i := s.1
  have eq : D.edge s=m := D.edge.apply_symm_apply _
  let fresh := D.tag i
  refine ⟨e,ne,D.core,fresh,D.rank_drop,?_,⟨D.cycleLift i,D.cycleLift_injective i⟩,?_,?_⟩
  · apply Finset.sup_le
    intro v _
    exact (D.degree_bound i v).trans (Finset.le_sup (f := fun z => F.graph.degree z) (mem_univ _))
  · intro a h
    obtain ⟨t,_,ht⟩ := mem_map.mp h
    exact ((edge_survives ..).mp (D.edge t).property).2 (congrArg Subtype.val ht)
  · intro a hit
    apply mem_map.mpr
    refine ⟨s,(mem_lift ..).mpr (mem_map.mpr ⟨fresh,hit,?_⟩),?_⟩
    · simp [selectLink,choice,fresh,i]
    · exact Subtype.ext (congrArg (fun t : (eraseEdge F.graph e).edgeSet => t.val) eq)

end DistinctCycleLengths.RigidApex.SmoothedDeletion
