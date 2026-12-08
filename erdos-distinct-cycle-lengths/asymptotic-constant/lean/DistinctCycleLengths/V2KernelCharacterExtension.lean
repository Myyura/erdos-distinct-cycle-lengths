module
public import DistinctCycleLengths.V2KernelDeletionCharacters
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Extension of a character of the actual even-edge space to an
additive functional on all edge sets, including individual shore
restrictions that need not be circulations. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh Mesh.EarCount
open scoped Classical symmDiff
noncomputable section

variable {E V : Type} [Fintype E] [DecidableEq E]
def GlobalCharacter (ψ : Finset E → ZMod 2) : Prop :=
  ∀ S T, ψ (S ∆ T) = ψ S + ψ T

omit [Fintype E] in
theorem global_coordinate (e : E) : GlobalCharacter (fun S => chi S e) := by
  intro S T
  have two : (1:ZMod 2)+1=0 := by decide
  by_cases a : e∈S <;> by_cases b : e∈T <;> simp [chi,mem_symmDiff,a,b,two]

omit [Fintype E] in
theorem global_zero {ψ : Finset E → ZMod 2} (g : GlobalCharacter ψ) : ψ ∅=0 := by
  have z := g ∅ ∅
  rw [symmDiff_self] at z
  exact (add_left_cancel (a:=ψ ∅) (show ψ ∅+0=ψ ∅+ψ ∅ by simpa using z)).symm

private def support (x : E → ZMod 2) := univ.filter (fun e => x e≠0)
private theorem supp_add (x y : E → ZMod 2) : support (x+y) = support x ∆ support y := by
  ext e
  have bits (a b : ZMod 2) : a+b ≠ 0 ↔ (a≠0 ∧ ¬b≠0) ∨ (b≠0 ∧ ¬a≠0) := by decide +revert
  simp only [support,mem_filter,mem_univ,true_and,mem_symmDiff,Pi.add_apply,bits]

private theorem supp_chi (S : Finset E) : support (chi S) = S := by ext e; simp [support,chi]

theorem xor_circulation {g : E → V × V} {S T : Finset E}
    (es : Circulation g S) (et : Circulation g T) : Circulation g (S ∆ T) := by
  intro f
  have mask (R : Finset E) : moment g R f = ∑ e, chi R e*(f (g e).1+f (g e).2) := by
    unfold moment
    simp only [chi,ite_mul,one_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter]
  simp only [mask,global_coordinate _ S T,add_mul,sum_add_distrib]
  rw [←mask,←mask,es f,et f,zero_add]

private def evenSubspace (g : E → V × V) : Submodule (ZMod 2) (E → ZMod 2) where
  carrier := {x | Circulation g (support x)}
  zero_mem' := by simp [support,Circulation,moment]
  add_mem' {x y} ex ey := by
    change Circulation g (support (x+y))
    rw [supp_add]
    exact xor_circulation ex ey
  smul_mem' a x ex := by
    have two : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
    rcases two a with rfl|rfl
    · change Circulation g (support (0 • x)); simp [support,Circulation,moment]
    · simpa only [one_smul] using ex

/-- A character defined only on the cycle space agrees on every actual
even set with a character on the full binary edge space. -/
theorem extend_character (g : E → V × V) {χ : Finset E → ZMod 2} (linear : Character g χ) :
    ∃ ψ : Finset E → ZMod 2, GlobalCharacter ψ ∧
      ∀ S, Circulation g S → ψ S = χ S := by
  have ez : Circulation g ∅ := by simp [Circulation,moment]
  have zero : χ ∅=0 := by
    have z := linear ∅ ∅ ez ez
    simp only [symmDiff_self] at z
    exact (add_left_cancel (a:=χ ∅) (show χ ∅+0=χ ∅+χ ∅ by simpa using z)).symm
  let f : evenSubspace g →ₗ[ZMod 2] ZMod 2 := {
    toFun := fun x => χ (support x.val)
    map_add' := fun x y => by
      change χ (support (x.val+y.val))=_
      rw [supp_add,linear _ _ x.property y.property]
    map_smul' := fun a x => by
      have b : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
      rcases b a with rfl|rfl <;> simp [support,zero] }
  obtain ⟨l,ext⟩ := f.exists_extend
  refine ⟨fun S => l (chi S), ?_, ?_⟩
  · intro S T
    have eq : chi (S ∆ T) = chi S + chi T := funext (fun e => global_coordinate e S T)
    change l (chi (S ∆ T)) = l (chi S)+l (chi T)
    rw [eq,l.map_add]
  · intro S es
    have mem : chi S ∈ evenSubspace g := by change Circulation g (support (chi S)); rwa [supp_chi]
    have eq := DFunLike.congr_fun ext (⟨chi S,mem⟩ : evenSubspace g)
    simpa [f,supp_chi] using eq

end
end DistinctCycleLengths.V2.TwoState.Hull
