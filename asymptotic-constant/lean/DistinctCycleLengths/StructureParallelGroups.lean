module
public import DistinctCycleLengths.StructureRigidCut
public import DistinctCycleLengths.StructureBlockCenter

/-! Grouping a multigraph's original edges above a simple skeleton.
Each grouped edge carries the parallel composition of its individual
networks, with endpoint reversals recorded explicitly. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh.Subdivision
open scoped Classical
variable {I V J X : Type*} (g : I → V × V) (k : J → X × X)

structure Bundling (g : I → V × V) (k : J → X × X) where
  tag : I → J
  onto : Function.Surjective tag
  vert : X ≃ V
  ends : ∀ i, SameEnds (onEnds vert (k (tag i))) (g i)

namespace Bundling
variable {g k} (D : Bundling g k)
abbrev Fiber (j : J) := {i : I // D.tag i=j}

def poles (j : J) (i : D.Fiber j) : External PEmpty.{1} × External PEmpty.{1} :=
  if D.vert (k j).1 = (g i.val).1 then (.inl false,.inl true) else (.inl true,.inl false)

def recover : (X ⊕ Private (fun _ : J => PEmpty.{1})) ≃ V where
  toFun := fun | .inl x => D.vert x | .inr ⟨_,w⟩ => nomatch w
  invFun := fun v => .inl (D.vert.symm v)
  left_inv := by rintro (x|⟨_,w⟩); simp; exact nomatch w
  right_inv := fun v => D.vert.apply_symm_apply v

def representation : EndpointIso (expand k D.poles) g where
  edge := {
    toFun := fun z => z.2.val
    invFun := fun i => ⟨D.tag i,⟨i,rfl⟩⟩
    left_inv := by rintro ⟨j,i,eq⟩; subst j; rfl
    right_inv := fun _ => rfl }
  vertex := D.recover
  incidence := by
    rintro ⟨j,i,eq⟩
    subst j
    have same := D.ends i
    rcases same with h|h
    · have f := congrArg Prod.fst h
      change D.vert (k (D.tag i)).1=(g i).1 at f
      simp only [expand,onEnds,poles,f,ite_true,port,recover,Equiv.coe_fn_mk]
      have z : D.vert (k (D.tag i)).2=(g i).2 := congrArg Prod.snd h
      exact Prod.ext rfl z
    · have f := congrArg Prod.fst h
      have t := congrArg Prod.snd h
      by_cases a : D.vert (k (D.tag i)).1=(g i).1
      · simp only [expand,onEnds,poles,a,ite_true,port,recover,Equiv.coe_fn_mk]
        exact Prod.ext rfl (t.trans (a.symm.trans f))
      · simp only [expand,onEnds,poles,a,ite_false,port,recover,Equiv.coe_fn_mk]
        exact Prod.ext t f

theorem poles_differ (j : J) (i : D.Fiber j) : (D.poles j i).1 ≠ (D.poles j i).2 := by
  unfold poles; split <;> simp

theorem poles_whole (j : J) : Whole (D.poles j) := by
  obtain ⟨i,eq⟩ := D.onto j
  let z : D.Fiber j := ⟨i,eq⟩
  refine ⟨⟨.inl false,trivial⟩,?_⟩
  intro c h x _ y _
  have p := h z trivial trivial trivial
  have same : c (.inl false)=c (.inl true) := by unfold poles at p; split at p <;> grind
  rcases x with x|z <;> rcases y with y|t
  · cases x <;> cases y <;> first | rfl | exact same | exact same.symm
  · exact nomatch t
  · exact nomatch z
  · exact nomatch z

theorem poles_closed [Fintype I] (j : J) :
    BiconnectedOn (markedClosure (D.poles j) (.inl false) (.inl true)) univ univ := by
  intro ban
  cases ban with
  | none =>
    simp only [alive,ne_eq,reduceCtorEq,not_false_eq_true,mem_univ,and_self]
    exact ⟨(D.poles_whole j).1,fun c h => (D.poles_whole j).2 c (fun e => h (some e))⟩
  | some x =>
    rcases x with t|q
    · refine ⟨⟨.inl (!t),mem_univ _,by cases t <;> simp [alive]⟩,?_⟩
      rintro c _ (x|z) hx (y|w) hy
      · cases t <;> cases x <;> cases y <;> simp_all [alive]
      · exact nomatch w
      · exact nomatch z
      · exact nomatch z
    · exact nomatch q

variable {B W : I → Type*} (M : (i : I) → B i → External (W i) × External (W i))
def grouped := composeNetworks D.poles (fun z => M (D.representation.edge z))
def groupedIso : EndpointIso (expand k (D.grouped M)) (expand g M) :=
  EndpointIso.trans (⟨regroupEdges,regroupVertices,expanded_composition k D.poles _⟩ :
    EndpointIso _ _) (D.representation.expand M)

theorem grouped_whole (hc : ∀ i,Whole (M i)) (j : J) : Whole (D.grouped M j) :=
  composed_whole D.poles (fun z => M (D.representation.edge z)) j (D.poles_whole j) (fun _ => hc _)

theorem grouped_closed [Fintype I] [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]
    (hN : ∀ i,Whole (M i)) (bi : ∀ i,BiconnectedOn (markedClosure (M i) (.inl false) (.inl true)) univ univ)
    (j : J) : BiconnectedOn (markedClosure (D.grouped M j) (.inl false) (.inl true)) univ univ :=
  composed_closed D.poles (fun z => M (D.representation.edge z)) j (D.poles_differ j) (D.poles_whole j) (D.poles_closed j) (fun _ => hN _) (fun _ => bi _)

theorem grouped_noloop (nl : ∀ i z,(M i z).1 ≠ (M i z).2) (j : J) (e) :
    (D.grouped M j e).1 ≠ (D.grouped M j e).2 := by
  rintro eq
  rcases e with ⟨z,e⟩
  apply nl z.val e
  apply port_injective (D.poles j) z (D.poles_differ j z)
  exact (innerVertex j).injective eq

end Bundling
end DistinctCycleLengths.Structure
