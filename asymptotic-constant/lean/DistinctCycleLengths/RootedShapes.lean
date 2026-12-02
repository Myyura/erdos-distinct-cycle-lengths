module
public import DistinctCycleLengths.RootedNode

/-! Naming all skeleton edges and vertices by finite ordinals preserves
the parallel, series and marked rigid alternatives. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.NetworkBudget
open Finset RigidApex Structure TwoTrees Mesh Mesh.Subdivision Mesh.EarCount
open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V]

def indexed (g : I→V×V) : Edges (Fintype.card I) (Fintype.card V) :=
  fun i => onEnds (Fintype.equivFin V) (g ((Fintype.equivFin I).symm i))

def indexedIso (g : I→V×V) : EndpointIso (indexed g) g where
  vertex := (Fintype.equivFin V).symm
  edge := (Fintype.equivFin I).symm
  incidence i := by simp [indexed,onEnds]

variable {g : I→V×V} {u v : V}
def Presented.ofShape (shape : Shape (indexed g) (Fintype.equivFin V u) (Fintype.equivFin V v)) :
    Presented g u v :=
  ⟨_,_,_,_,_,shape,indexedIso g,(Fintype.equivFin V).symm_apply_apply _,(Fintype.equivFin V).symm_apply_apply _⟩

def Presented.parallel (same : ∀i,SameEnds (g i) (u,v)) : Presented g u v := by
  apply Presented.ofShape
  apply Shape.parallel
  intro j
  rcases same ((Fintype.equivFin I).symm j) with eq|eq
  · exact Or.inl (congrArg (onEnds (Fintype.equivFin V)) eq)
  · exact Or.inr (congrArg (onEnds (Fintype.equivFin V)) eq)

variable [DecidableEq V]
theorem indexed_path (path : PathSet g u v univ) :
    PathSet (indexed g) (Fintype.equivFin V u) (Fintype.equivFin V v) univ := by
  let j := Fintype.equivFin I
  let q := Fintype.equivFin V
  have degree_eq (x : V) : degree (indexed g) univ (q x)=degree g univ x := by
    unfold degree
    rw [← j.sum_comp]
    simp [indexed,onEnds,j,q]
  refine ⟨⟨?_,?_⟩,(degree_eq _).trans path.2.1,(degree_eq _).trans path.2.2.1,?_⟩
  · obtain ⟨i,_⟩ := path.1.1
    exact ⟨j i,mem_univ _⟩
  · intro c ok a _ b _
    obtain ⟨a,rfl⟩ := j.surjective a
    obtain ⟨b,rfl⟩ := j.surjective b
    have align (i : I) (_ : i∈(univ:Finset I)) : c (q (g i).1)=c (q (g i).2) := by
      simpa [indexed,j,q,onEnds] using ok (j i) (mem_univ _)
    simpa [indexed,j,q,onEnds] using path.1.2 (c ∘ q) align a (mem_univ _) b (mem_univ _)
  · intro z hu hv
    obtain ⟨z,rfl⟩ := q.surjective z
    rw [degree_eq]
    exact path.2.2.2 z (fun eq => hu (congrArg _ eq)) (fun eq => hv (congrArg _ eq))

def Presented.series (path : PathSet g u v univ) : Presented g u v :=
  Presented.ofShape (.series (indexed_path path))

end DistinctCycleLengths.NetworkBudget
end
