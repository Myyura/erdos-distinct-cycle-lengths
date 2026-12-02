module
public import DistinctCycleLengths.RootedSimpleBase
public import DistinctCycleLengths.StructureSimpleCenter
public import Mathlib.Logic.Equiv.Fin.Basic

/-! After parallel copies have been grouped, deleting the parent from a
three-connected skeleton gives a marked rigid node. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.NetworkBudget
open Finset RigidApex Structure TwoTrees Mesh Mesh.Subdivision Mesh.EarCount SimpleGraph
open scoped Classical

def Presented.rigid (F : Skeleton) (t : F.Edge) :
    Presented (without (ends F.graph) t) (ends F.graph t).1 (ends F.graph t).2 := by
  let A := {e : F.Edge // e≠t}
  let d := Fintype.card A
  let q := Fintype.equivFin A
  let g : Edges d F.n := fun i => ends F.graph (q.symm i).val
  let e : F.Edge ≃ Fin (d+1) := ((Equiv.optionSubtypeNe t).symm.trans q.optionCongr).trans (finSuccEquiv d).symm
  let mark : MarkedRigid g (ends F.graph t).1 (ends F.graph t).2 := {
    F := F
    edge := e
    vertex := Equiv.refl _
    incidence := by
      intro a
      apply Or.inl
      by_cases same : a=t
      · subst a
        have eq : e t=0 := by
          change (finSuccEquiv d).symm (q.optionCongr ((Equiv.optionSubtypeNe t).symm t))=0
          rw [Equiv.optionSubtypeNe_symm_self]
          exact finSuccEquiv_symm_none
        rw [eq]
        rfl
      · let a' : A := ⟨a,same⟩
        have eq : e a=(q a').succ := by
          change (finSuccEquiv d).symm (q.optionCongr ((Equiv.optionSubtypeNe t).symm a))=_
          rw [Equiv.optionSubtypeNe_symm_of_ne same]
          exact finSuccEquiv_symm_some _
        rw [eq]
        change ends F.graph a=ends F.graph (q.symm (q a')).val
        rw [q.symm_apply_apply] }
  exact ⟨d,F.n,g,_,_,.rigid mark,⟨q.symm,Equiv.refl _,fun _ => rfl⟩,rfl,rfl⟩

variable {I V : Type} [Fintype I] [Fintype V] (g : I→V×V)
variable (nl : ∀ i,(g i).1≠(g i).2)
def simpleK := (underlying g).comap (Fintype.equivFin V).symm

def edgeTag (i : I) : (simpleK g).edgeSet :=
  let f := Fintype.equivFin V
  ⟨s(f (g i).1,f (g i).2),by
    change (underlying g).Adj (f.symm (f (g i).1)) (f.symm (f (g i).2))
    simp only [Equiv.symm_apply_apply]
    exact ⟨nl i,i,Or.inl rfl⟩⟩

def simpleBunch : Bundling g (ends (simpleK g)) where
  tag := edgeTag g nl
  vert := (Fintype.equivFin V).symm
  onto := by
    intro e
    let j := Fintype.equivFin V
    let x := e.val.out.1
    let y := e.val.out.2
    have xy : s(x,y)=e.val := e.val.out_eq
    have ep : (simpleK g).Adj x y := by change s(x,y)∈(simpleK g).edgeSet; rw [xy]; exact e.property
    obtain ⟨_,a,ha⟩ := ep
    refine ⟨a,Subtype.ext ?_⟩
    change s(j (g a).1,j (g a).2)=e.val
    rw [←xy]
    rcases ha with h|h
    · exact Sym2.eq_iff.mpr (Or.inl ⟨j.eq_symm_apply.mp (congrArg Prod.fst h).symm,
        j.eq_symm_apply.mp (congrArg Prod.snd h).symm⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨j.eq_symm_apply.mp (congrArg Prod.snd h).symm,
        j.eq_symm_apply.mp (congrArg Prod.fst h).symm⟩)
  ends i := by
    have out := (edgeTag g nl i).val.out_eq
    let f := Fintype.equivFin V
    have h : s((ends (simpleK g) (edgeTag g nl i)).1,(ends (simpleK g) (edgeTag g nl i)).2)=
        s(f (g i).1,f (g i).2) := out
    rcases Sym2.eq_iff.mp h with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl (Prod.ext (f.symm_apply_eq.mpr a) (f.symm_apply_eq.mpr b))
    · exact Or.inr (Prod.ext (f.symm_apply_eq.mpr a) (f.symm_apply_eq.mpr b))

include nl in
theorem rigid_hole_rule (bi : BiconnectedOn g univ univ) (h : VertexConnectivity (underlying g) 3) : HoleRule g := by
  let F : Skeleton := ⟨_,simpleK g,connectivity_comap_equiv _ _ h⟩
  apply simple_bundle_rule (simpleBunch g nl) bi
  · intro e eq
    have diag : e.val.IsDiag := by rw [←e.val.out_eq,Sym2.mk_isDiag_iff]; exact eq
    exact (simpleK g).not_isDiag_of_mem_edgeSet e.property diag
  · rw [Fintype.card_fin]; exact Nat.le_of_lt h.1
  · intro e
    exact ⟨Presented.rigid F e⟩

end DistinctCycleLengths.NetworkBudget
end
