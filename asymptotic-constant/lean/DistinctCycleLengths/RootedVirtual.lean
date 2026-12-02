module
public import DistinctCycleLengths.RootedHole

/-! Opening the virtual parent edge and composing the remaining real
children. No copies of the virtual edge survive in the output. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.NetworkBudget
open Finset RigidApex Structure TwoTrees Mesh Mesh.Subdivision
open scoped Classical
variable {I X : Type} {B W : I→Type}
variable (g : I→X×X) (u v : X) (M : (i : I)→B i→External (W i)×External (W i))

def leaveBlank : (i : Option I)→withEmpty B i→External (withEmpty W i)×External (withEmpty W i)
  | none,e => nomatch e
  | some i,e => M i e

def dropNone {A : I→Type} : Private (withEmpty A) ≃ Private A where
  toFun := fun | ⟨none,z⟩ => nomatch z | ⟨some i,a⟩ => ⟨i,a⟩
  invFun := fun ⟨i,a⟩ => ⟨some i,a⟩
  left_inv := by rintro ⟨_|i,a⟩; exact nomatch a; rfl
  right_inv := by rintro ⟨i,a⟩; rfl

def blankIso : EndpointIso (expand (markedClosure g u v) (leaveBlank M)) (expand g M) where
  edge := dropNone
  vertex := unmarkVertices
  incidence := by
    rintro ⟨_|i,e⟩
    · exact nomatch e
    · have eq (z : External (W i)) :
          unmarkVertices (port (markedClosure g u v) (some i) z)=port g i z := by
        rcases z with b|w
        · cases b <;> rfl
        · rfl
      exact Prod.ext (eq (M i e).1) (eq (M i e).2)

variable [∀i,Fintype (B i)] [∀i,Fintype (W i)]
theorem HoleRule.fill (rule : HoleRule (markedClosure g u v)) (hc : Whole g)
    (R : ∀ i,Nonempty (Parsed (M i) (.inl false) (.inl true))) :
    Nonempty (Parsed (expand g M) (.inl u) (.inl v)) := by
  have del : VertexConnected (markedClosure g u v) (fun _ => True) (·≠none) :=
    ⟨hc.1,fun c ok => hc.2 c (fun i _ => ok (some i) (by simp))⟩
  have parsed := rule none del (withEmpty B) (withEmpty W) (leaveBlank M)
    (inferInstanceAs (IsEmpty PEmpty)) (inferInstanceAs (IsEmpty PEmpty)) (by
      rintro (_|i) ne
      · contradiction
      · exact R i)
  exact ⟨parsed.some.transport (blankIso g u v M) rfl rfl⟩

variable {J : Type} {A Z : J→Type} {K L : Private A→Type}
variable (N : (i : J)→A i→External (Z i)×External (Z i))
variable (T : (e : Private A)→K e→External (L e)×External (L e))
def composedIso (i : J) : EndpointIso (expand (N i) (fun e => T ⟨i,e⟩)) (composeNetworks N T i) :=
  ⟨Equiv.refl _,innerVertex i,fun _ => rfl⟩

def unitShape : Presented unitNetwork.{0,0} (.inl false) (.inl true) :=
  Presented.parallel (fun _ => Or.inl rfl)

end DistinctCycleLengths.NetworkBudget
end
