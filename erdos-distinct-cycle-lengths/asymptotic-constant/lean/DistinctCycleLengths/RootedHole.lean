module
public import DistinctCycleLengths.RootedShapes
public import Mathlib.Logic.Equiv.Option

/-! The parent edge is an empty substitution slot, with neither real
edges nor private vertices. This convention is stable under folding
either side of a proper two-sum. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.NetworkBudget
open Finset RigidApex Structure TwoTrees Mesh Mesh.Subdivision
open scoped Classical
variable {I X : Type} {g : I→X×X}

def without (g : I→X×X) (t : I) (e : {i // i≠t}) := g e.val

def HoleRule (g : I→X×X) : Prop :=
  ∀ t : I, VertexConnected g (fun _ => True) (·≠t) →
    ∀ (B W : I→Type) [∀i,Fintype (B i)] [∀i,Fintype (W i)]
    (M : (i:I)→B i→External (W i)×External (W i)),
    IsEmpty (B t) → IsEmpty (W t) →
    (∀i,i≠t → Nonempty (Parsed (M i) (.inl false) (.inl true))) →
    Nonempty (Parsed (expand g M) (.inl (g t).1) (.inl (g t).2))

theorem without_whole (t : I) (hc : VertexConnected g (fun _ => True) (·≠t)) :
    Whole (without g t) := ⟨hc.1,fun c ok => hc.2 c (fun i hi => ok ⟨i,hi⟩ trivial)⟩

def withoutClosure (g : I→X×X) (t : I) :
    EndpointIso (markedClosure (without g t) (g t).1 (g t).2) g where
  edge := Equiv.optionSubtypeNe t
  vertex := Equiv.refl _
  incidence := by rintro (_|i) <;> rfl

variable {B W : I→Type} (t : I) (M : (i : I)→B i→External (W i)×External (W i))

def dropEmpty {A : I→Type} (h : IsEmpty (A t)) :
    ((i : {i // i≠t}) × A i.val) ≃ ((i : I) × A i) where
  toFun := fun ⟨i,a⟩ => ⟨i.val,a⟩
  invFun := fun ⟨i,a⟩ => ⟨⟨i,fun eq => h.false (eq ▸ a)⟩,a⟩
  left_inv := by rintro ⟨⟨i,_⟩,a⟩; rfl
  right_inv := by rintro ⟨i,a⟩; rfl

def emptySlotIso (emptyE : IsEmpty (B t)) (emptyW : IsEmpty (W t)) :
    EndpointIso (expand (without g t) (fun i => M i.val)) (expand g M) where
  edge := dropEmpty t emptyE
  vertex := Equiv.sumCongr (Equiv.refl _) (dropEmpty t emptyW)
  incidence := by
    rintro ⟨i,e⟩
    have eq (z : External (W i.val)) :
        Equiv.sumCongr (Equiv.refl X) (dropEmpty t emptyW) (port (without g t) i z) =
          port g i.val z := by
      rcases z with b|w
      · cases b <;> rfl
      · rfl
    exact Prod.ext (eq (M i.val e).1) (eq (M i.val e).2)

variable [Fintype X] [Fintype I]
theorem hole_rule_of_shapes (nl : ∀i,(g i).1≠(g i).2) (bi : BiconnectedOn g univ univ)
    (shapes : ∀ i,Nonempty (Presented (without g i) (g i).1 (g i).2)) : HoleRule g := by
  intro t connected B W _ _ M he hw children
  let s := (shapes t).some
  let R (i : {i // i≠t}) := (children i.val i.property).some
  let Z := s.parse R (nl _) (without_whole _ connected) (fun i => nl i.val)
    ((withoutClosure g t).symm.bi bi)
  exact ⟨Z.transport (emptySlotIso t M he hw) rfl rfl⟩

end DistinctCycleLengths.NetworkBudget
end
