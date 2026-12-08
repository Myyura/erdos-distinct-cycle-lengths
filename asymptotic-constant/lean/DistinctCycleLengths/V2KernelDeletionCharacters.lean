module
public import DistinctCycleLengths.V2KernelDeletionLifting

/-! Deletion averaging preserves every cut-space character constraint used
by the high-rank source. A character vanishing on one deletion is the
indicator of that very edge on the binary cycle space. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Finset Mesh Mesh.Subdivision Mesh.EarCount
open scoped Classical symmDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ} (G : Edges m n)

def Character {E V : Type} [DecidableEq E] (h : E → V × V) (χ : Finset E → ZMod 2) :=
  ∀ S T, Circulation h S → Circulation h T → χ (S ∆ T)=χ S + χ T

def NontrivialCharacter {E V : Type} (h : E → V × V) (χ : Finset E → ZMod 2) :=
  ∃ S, Circulation h S ∧ χ S≠0

theorem character_coordinate (χ : Finset (Fin m) → ZMod 2) (add : Character G χ)
    (nz : NontrivialCharacter G χ) (d : Fin m)
    (vanish : ∀ S,Circulation G S → d∉S → χ S=0)
    (T : Finset (Fin m)) (even : Circulation G T) : χ T≠0 ↔ d∈T := by
  obtain ⟨S,es,odd⟩ := nz
  have contains : d∈S := by by_contra h; exact odd (vanish _ es h)
  refine ⟨fun h => by by_contra no; exact h (vanish _ even no),?_⟩
  intro member zero
  have et : Circulation G (S ∆ T) := circulation_iff.mpr (fun v => by
    rw [boundary_symmetric_difference,circulation_iff.mp es v,circulation_iff.mp even v,zero_add])
  have h := vanish _ et (by simp [mem_symmDiff,contains,member])
  rw [add _ _ es even,zero,add_zero] at h
  exact odd h

theorem averaged_odd_mass (u : Fin m → Actual G → ℝ) (enough : 2≤m)
    (zero : ∀ e c,e∈c.val → u e c=0)
    (unit : ∀ d e,d≠e → (∑ c,if e∈c.val then u d c else 0)=1)
    (χ : Finset (Fin m) → ZMod 2) (add : Character G χ) (nz : NontrivialCharacter G χ)
    (child : ∀ d, (∃ S,Circulation G S ∧ d∉S ∧ χ S≠0) →
      1≤∑ c : Actual G, if χ c.val≠0 then u d c else 0) :
    1 ≤ ∑ c : Actual G, if χ c.val≠0 then deletionMean G u c else 0 := by
  by_cases survives : ∀ d : Fin m,∃ S,Circulation G S ∧ d∉S ∧ χ S≠0
  · have row (c : Actual G) : (if χ c.val≠0 then deletionMean G u c else 0) =
        (∑ d,if χ c.val≠0 then u d c else 0)/((m:ℝ)-1) := by
      by_cases h : χ c.val=0 <;> simp [h,deletionMean]
    simp_rw [row]
    rw [←sum_div,sum_comm]
    apply (le_div_iff₀ (by exact_mod_cast (by omega : (0:ℤ)<m-1))).mpr
    have lower := sum_le_sum (s:=univ) (fun d _ => child d (survives d))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at lower
    linarith only [lower]
  · push Not at survives
    obtain ⟨d,vanish⟩ := survives
    have val (c : Actual G) := character_coordinate G χ add nz d vanish c.val
      ((abstract_circuit_iff ..).mpr ((mem_cycles_iff ..).mp c.property)).2.1
    simp_rw [val]
    exact (deletion_load G u enough zero unit d).ge

theorem deletion_half (u : Fin m → Actual G → ℝ) (enough : 2≤m)
    (zero : ∀ e c,e∈c.val → u e c=0) (small : ∀ d c,u d c≤1/2) (c : Actual G) :
    deletionMean G u c≤1/2 := by
  have non := ((abstract_circuit_iff ..).mpr ((mem_cycles_iff ..).mp c.property)).1
  obtain ⟨e,hit⟩ := non
  unfold deletionMean
  apply (div_le_iff₀ (by exact_mod_cast (by omega : (0:ℤ)<m-1))).mpr
  rw [←sum_erase_add _ _ (mem_univ e),zero e c hit,add_zero]
  have b := sum_le_sum (s:=univ.erase e) (fun d _ => small d c)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    Nat.cast_sub (by omega : 1≤m),Nat.cast_one,mul_comm] at b
  exact b

namespace Deletion

theorem mapped_character (d : Fin m) (χ : Finset (Fin m) → ZMod 2) (add : Character G χ) :
    Character (erased G d) (fun S => χ (S.map (Function.Embedding.subtype _))) := by
  intro S T e f
  rw [←add _ _ ((mapped_even G d S).mpr e) ((mapped_even G d T).mpr f)]
  apply congrArg χ
  ext z
  by_cases hd : z=d
  · subst z
    simp [mem_symmDiff]
  · let k : Survives d := ⟨z,hd⟩
    change k.val∈(S ∆ T).map _ ↔ k.val∈(S.map _ ∆ T.map _)
    simp [mem_symmDiff,k.property]

theorem retained_characters (enough : 2≤m) (v : ∀ d,Child G d → ℝ)
    (unit : ∀ d (e : Survives d),(∑ t,if e∈t.val then v d t else 0)=1)
    (character : ∀ d (χ : Finset (Survives d) → ZMod 2),
      Character (erased G d) χ → NontrivialCharacter (erased G d) χ →
      1≤∑ t : Child G d,if χ t.val≠0 then v d t else 0)
    (χ : Finset (Fin m) → ZMod 2) (add : Character G χ) (nz : NontrivialCharacter G χ) :
    1≤∑ c : Actual G,if χ c.val≠0 then deletionMean G (fun d => extend G d (v d)) c else 0 := by
  refine averaged_odd_mass G _ enough (fun d c hit => by simp [extend,hit]) ?_ χ add nz ?_
  · intro d e ne
    have t := total G d (v d) (fun c w => if e∈c.val then w else 0) (fun _ => by simp)
    rw [t,←unit d ⟨e,ne.symm⟩]
    apply sum_congr rfl
    intro c _
    have eq : e∈((map G d c).val).val ↔ (⟨e,ne.symm⟩ : Survives d) ∈ c.val := by
      exact mem_map' (f:=Function.Embedding.subtype _) (a:=⟨e,ne.symm⟩)
    simp [eq]
  · rintro d ⟨S,ev,off,odd⟩
    let ψ (s : Finset (Survives d)) := χ (s.map (Function.Embedding.subtype _))
    have src : NontrivialCharacter (erased G d) ψ := by
      let s := S.subtype (·≠d)
      have eq : s.map (Function.Embedding.subtype _)=S :=
        subtype_map_of_mem (p:=fun e => e≠d) (fun e he eq => off (eq ▸ he))
      refine ⟨s,(mapped_even G d s).mp (eq.symm ▸ ev),?_⟩
      simpa only [ψ,eq] using odd
    have t := total G d (v d) (fun c w => if χ c.val≠0 then w else 0) (fun _ => by simp)
    rw [t]
    exact character d ψ (mapped_character G d χ add) src

end Deletion
end
end DistinctCycleLengths.V2.TwoState.Hull
