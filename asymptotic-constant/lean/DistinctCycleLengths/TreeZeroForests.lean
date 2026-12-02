module
public import DistinctCycleLengths.TreeStationCircuits

/-! The deleted labels in each of the three independently chosen zero
sets form forests, also when the stations contain cycles. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.TwoTrees
open Finset Mesh.EarCount
open scoped Classical

variable {A V I : Type*} {B W : I → Type*}
variable (tree : A → V × V) (site : I → V) (station : (i : I) → B i → External (W i) × External (W i))

theorem forest_on_embedded {E X Y J : Type*} (f : E → X × X) (g : J → Y × Y)
    (h : Forest f) (i : J ↪ E) (j : X ↪ Y) (ends : ∀e,g e=onEnds j (f (i e))) : Forest g := by
  intro S T same
  apply Finset.map_injective i
  apply h
  intro c
  let color (y : Y) : ZMod 2 := if hy : ∃ x,j x=y then c hy.choose else 0
  have hit (x) : color (j x)=c x := by
    have yes : ∃ a,j a=j x := ⟨x,rfl⟩
    simp only [color,dite_eq_left yes,j.injective yes.choose_spec]
  have trace (U : Finset J) : moment g U color=moment f (U.map i) c := by
    simp only [moment,sum_map,ends,onEnds,hit]
  exact (trace S).symm.trans ((same color).trans (trace T))

def treeCopies (tree : A→V×V) : A ⊕ A → (Bool × V) × (Bool × V)
  | .inl e => onEnds (Prod.mk false) (tree e)
  | .inr e => onEnds (Prod.mk true) (tree e)

theorem copies_forest (forest : Forest tree) : Forest (treeCopies tree) := by
  intro S T same
  have trace (U : Finset (A ⊕ A)) (c : V→ZMod 2) (b : Bool) :
      moment (treeCopies tree) U (fun v => if v.1=b then c v.2 else 0)=
        if b then moment tree U.toRight c else moment tree U.toLeft c := by
    rw [←toLeft_disjSum_toRight (u:=U)]
    cases b <;> simp [moment,sum_disjSum,treeCopies,onEnds]
  have left : S.toLeft=T.toLeft := forest _ _ fun c => by
    simpa [trace] using same (fun v => if v.1=false then c v.2 else 0)
  have right : S.toRight=T.toRight := forest _ _ fun c => by
    simpa [trace] using same (fun v => if v.1=true then c v.2 else 0)
  rw [←toLeft_disjSum_toRight (u:=S),←toLeft_disjSum_toRight (u:=T),left,right]

private def leftOf {D C : Type*} (K : Finset D) : ↥(K.disjSum (∅:Finset C)) ↪ D where
  toFun e := match e with
    | ⟨.inl d,_⟩ => d
    | ⟨.inr _,h⟩ => by simp at h
  inj' := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ eq
    rcases x with a|a <;> rcases y with b|b <;> simp at hx hy
    exact Subtype.ext (congrArg Sum.inl eq)

theorem in_zero_forest (forest : Forest tree) (L R : Finset A) :
    Forest (fun e : ↥(inZero (B:=B) L R) => original tree site station e.val) := by
  apply forest_on_embedded (treeCopies tree) _ (copies_forest tree forest) (leftOf (L.disjSum R))
    (Function.Embedding.inl ..)
  rintro ⟨((e|e)|e),h⟩
  · rfl
  · rfl
  · simp at h

theorem out_zero_forest (forest : Forest tree) (Z : Finset A) :
    Forest (fun e : ↥(treeZero (B:=B) Z) => collapsed tree site station e.val) := by
  let j : V ↪ OutV V W := ⟨fun v => .inl (some v),fun _ _ h => Option.some.inj (Sum.inl.inj h)⟩
  apply forest_on_embedded tree _ forest (leftOf Z) j
  rintro ⟨(e|e),h⟩
  · rfl
  · simp at h

end DistinctCycleLengths.TwoTrees
