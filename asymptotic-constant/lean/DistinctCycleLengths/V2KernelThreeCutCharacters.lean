module
public import DistinctCycleLengths.V2KernelCharacterExtension
public import DistinctCycleLengths.V2ThreeCutCoverage

/-! Physical characters on the two cubic caps of a three-edge cut. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.CutCharacter
open Finset Mesh.EarCount ThreeCut
open scoped Classical symmDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E A : Type} [DecidableEq E] [DecidableEq A]

abbrev Joined := (E ⊕ A) ⊕ Fin 3

def leftLift (S : Finset (E ⊕ Fin 3)) : Finset (Joined (E:=E) (A:=A)) :=
  splice S.toLeft ∅ S.toRight

def rightLift (S : Finset (A ⊕ Fin 3)) : Finset (Joined (E:=E) (A:=A)) :=
  splice ∅ S.toLeft ∅

private theorem left_xor (S T : Finset (E ⊕ Fin 3)) :
    leftLift (A:=A) (S ∆ T)=leftLift S ∆ leftLift T := by
  ext e; rcases e with (i|j)|k <;> simp [leftLift,splice,mem_symmDiff]

private theorem right_xor (S T : Finset (A ⊕ Fin 3)) :
    rightLift (E:=E) (S ∆ T)=rightLift S ∆ rightLift T := by
  ext e; rcases e with (i|j)|k <;> simp [rightLift,splice,mem_symmDiff]

variable {ψ : Finset (Joined (E:=E) (A:=A)) → ZMod 2}

theorem left_global (add : GlobalCharacter ψ) : GlobalCharacter (ψ ∘ leftLift) := by
  intro S T; simp only [Function.comp_apply,left_xor,add _ _]

theorem right_global (add : GlobalCharacter ψ) : GlobalCharacter (ψ ∘ rightLift) := by
  intro S T; simp only [Function.comp_apply,right_xor,add _ _]

theorem split (add : GlobalCharacter ψ) (l : Finset E) (r : Finset A) (k : Finset (Fin 3)) :
    ψ (splice l r k) = ψ (leftLift (l.disjSum k)) + ψ (rightLift (r.disjSum k)) := by
  rw [←add]
  congr 1
  ext e; rcases e with (i|j)|k <;> simp [leftLift,rightLift,splice,mem_symmDiff]

/-- Add an arbitrary linear functional of the common set of retained ports. -/
def portChar (tag : Fin 3 → ZMod 2) (K : Finset (Fin 3)) : ZMod 2 :=
  ∑ i,chi K i * tag i

theorem port_global (tag : Fin 3 → ZMod 2) : GlobalCharacter (portChar tag) := by
  intro S T
  simp only [portChar,global_coordinate _ S T,add_mul,sum_add_distrib]

def twist {B : Type} (ξ : Finset (B ⊕ Fin 3) → ZMod 2) (tag : Fin 3 → ZMod 2)
    (S : Finset (B ⊕ Fin 3)) := ξ S + portChar tag S.toRight

theorem twist_global {B : Type} [DecidableEq B] {ξ : Finset (B ⊕ Fin 3) → ZMod 2}
    (add : GlobalCharacter ξ) (tag : Fin 3 → ZMod 2) : GlobalCharacter (twist ξ tag) := by
  intro S T
  have eq : (S ∆ T).toRight=S.toRight ∆ T.toRight := by ext e; simp [mem_symmDiff]
  simp only [twist,eq,add _ _,port_global tag _ _]
  abel

theorem twist_ports (tag : Fin 3 → ZMod 2) : portChar tag ∅=0 := global_zero (port_global tag)

/-- All four parity-preserving patterns on the three pair classes are
actual boundary twists. The coordinates on the real ports may be taken
to be the very same three bits. -/
theorem prescribed_twist (b : Fin 3 → Bool)
    (even : Bool.xor (Bool.xor (b 0) (b 1)) (b 2)=false) (k : Fin 3) :
    portChar (fun j => if b j then 1 else 0) (ports (some k)) =
    if b k then 1 else 0 := by
  decide +revert

end
end DistinctCycleLengths.V2.TwoState.Hull.CutCharacter
