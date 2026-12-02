module

public import DistinctCycleLengths.TwoTrees

/-! Circulations after contracting specified edges of a finite multigraph. -/
@[expose] public section
namespace DistinctCycleLengths.TwoTrees
open Finset
open DistinctCycleLengths.Mesh.EarCount
open scoped BigOperators Classical

variable {E V : Type*}
def shrink (G : E → V × V) (Z : Finset E) : E →
    Components (fun e : ↥Z => G e.val) × Components (fun e : ↥Z => G e.val) :=
  fun e => onEnds (cl (fun e : ↥Z => G e.val)) (G e)

private theorem shrink_moment (G : E → V × V) (Z S : Finset E)
    (c : Components (fun e : ↥Z => G e.val) → ZMod 2) :
    moment (shrink G Z) S c = moment G S (c ∘ cl (fun e : ↥Z => G e.val)) := rfl

private theorem annihilates {G : E → V × V} {Z S : Finset E}
    (h : Circulation (shrink G Z) S) (c : V → ZMod 2)
    (a : ∀ e ∈ Z, c (G e).1 + c (G e).2 = 0) : moment G S c = 0 := by
  let q : Components (fun e : ↥Z => G e.val) → ZMod 2 := Quot.lift c (by
    rintro _ _ ⟨e,rfl,rfl⟩
    have hz := a e e.property
    calc c (G e).1 = c (G e).1 + (c (G e).2 + c (G e).2) := by simp [ZModModule.add_self]
         _ = c (G e).2 := by rw [← add_assoc,hz,zero_add])
  exact h q

/-- If a binary linear functional vanishes on every potential which is
constant on the contracted edges, it is the sum of a subset of their edge
functionals. This elementary elimination avoids any choice of spanning tree. -/
private theorem binary_elimination (G : E → V × V) (Z : Finset E) (F : (V → ZMod 2) → ZMod 2)
    (add : ∀ x y, F (x+y) = F x + F y)
    (kill : ∀ x, (∀ e ∈ Z, x (G e).1 + x (G e).2 = 0) → F x = 0) :
    ∃ T ⊆ Z, ∀ x, moment G T x = F x := by
  classical
  induction Z using Finset.induction_on generalizing F with
  | empty => exact ⟨∅,Subset.rfl,fun x => by simp [moment,kill x (by simp)]⟩
  | @insert e Z he ih =>
    by_cases already : ∀ x, (∀ j ∈ Z, x (G j).1 + x (G j).2 = 0) → F x = 0
    · obtain ⟨T,ht,h⟩ := ih F add already
      exact ⟨T,ht.trans (subset_insert ..),h⟩
    · push Not at already
      obtain ⟨y,hy,fy⟩ := already
      let b (x : V → ZMod 2) := x (G e).1 + x (G e).2
      have ba (x z : V → ZMod 2) : b (x+z) = b x + b z := by simp only [b,Pi.add_apply]; ac_rfl
      have gy (x : V → ZMod 2) (hx : ∀ j ∈ Z, x (G j).1 + x (G j).2 = 0) (ex : b x = 0) :
          F x = 0 := kill x (by simpa [Finset.forall_mem_insert,b] using And.intro ex hx)
      have nz : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      have by₁ : b y = 1 := nz _ (fun h => fy (gy y hy h))
      have fy₁ : F y = 1 := nz _ fy
      have comb : ∀ x, (∀ j ∈ Z, x (G j).1 + x (G j).2 = 0) → F x + b x = 0 := by
        intro x hx
        by_cases ex : b x = 0
        · rw [gy x hx ex,ex,zero_add]
        have ex₁ : b x = 1 := nz _ ex
        have hkill := gy (x+y) (fun j hj => by
          change (x _ + y _) + (x _ + y _) = 0
          calc _ = (x (G j).1 + x (G j).2) + (y (G j).1 + y (G j).2) := by ac_rfl
               _ = 0 := by rw [hx j hj, hy j hj,zero_add])
          (by rw [ba,ex₁,by₁,ZModModule.add_self])
        simpa only [add,fy₁,ex₁] using hkill
      obtain ⟨T,sub,hT⟩ := ih (fun x => F x + b x) (by intro x z; rw [add, ba]; ac_rfl) comb
      exact ⟨insert e T,insert_subset_insert _ sub, fun x => by
        simp only [moment,sum_insert (fun h => he (sub h))]
        change b x + moment G T x = _
        rw [hT]
        calc _ = F x + (b x + b x) := by ac_rfl
             _ = F x := by rw [ZModModule.add_self,add_zero]⟩

/-- A circulation of the quotient, avoiding its deleted edge labels,
lifts by adding a subset of the contracted edges. -/
theorem lift_after_shrink [DecidableEq E] (G : E → V × V) (Z S : Finset E) (hs : Disjoint S Z)
    (h : Circulation (shrink G Z) S) :
    ∃ R : Finset E, R \ Z = S ∧ Circulation G R := by
  obtain ⟨T,hT,eq⟩ := binary_elimination G Z (moment G S) (fun x y => by
    simp only [moment,Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ac_rfl)) (annihilates h)
  refine ⟨S ∪ T,?_,?_⟩
  · ext e; simp only [mem_sdiff,mem_union]; have hb := Finset.disjoint_left.mp hs; grind
  · intro c
    have dt := hs.mono_right hT
    simpa only [moment,sum_union dt] using (show moment G S c + moment G T c = 0 by
      rw [eq,ZModModule.add_self])

theorem drop_after_shrink [DecidableEq E] (G : E → V × V) (Z R : Finset E)
    (h : Circulation G R) : Circulation (shrink G Z) (R \ Z) := by
  intro c
  let p := c ∘ cl (fun e : ↥Z => G e.val)
  have zero : moment G (R ∩ Z) p = 0 := by
    apply sum_eq_zero
    intro e he
    have eq : cl (fun j : ↥Z => G j.val) (G e).1 = cl (fun j : ↥Z => G j.val) (G e).2 :=
      Quot.sound ⟨⟨e,(mem_inter.mp he).2⟩,rfl,rfl⟩
    simp [p,eq,ZModModule.add_self]
  have partition : R \ Z ∪ (R ∩ Z) = R := by ext e; simp; tauto
  have dis : Disjoint (R \ Z) (R ∩ Z) := Finset.disjoint_left.mpr (by
    intro e he hi; exact (mem_sdiff.mp he).2 (mem_inter.mp hi).2)
  have q := h p
  rw [← partition] at q
  change moment G (R \ Z) p = 0
  have sum_eq : moment G (R \ Z ∪ (R ∩ Z)) p = moment G (R \ Z) p + moment G (R ∩ Z) p := sum_union dis
  simpa only [sum_eq,zero,add_zero] using q

end DistinctCycleLengths.TwoTrees
