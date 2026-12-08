module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Ring

/-! Coordinatewise accounting of the signed polynomial jumps. Each source
interval contributes its three coefficients at entry and subtracts them at
exit. The inverse locations certify a genuine bijection even when different
rows have identical knots, endpoints, or polynomials. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile
open Finset

abbrev Coeff := ℤ × ℤ × ℤ

structure SourcePiece where
  row : Nat
  lo : Nat
  hi : Nat
  enter : Nat
  leave : Nat
  coeff : Coeff
deriving Inhabited

structure Knot where
  numerator : Nat
  denominator : Nat
  refs : List Nat
  coeff : Coeff
deriving Inhabited

structure Sweep where
  count : Nat
  knots : Nat
  source : Nat → SourcePiece
  knot : Nat → Knot

namespace Sweep

def position (s : Sweep) (tag : Nat) : Nat × Nat :=
  let p := s.source (tag / 2)
  if tag % 2 = 0 then (p.lo,p.enter) else (p.hi,p.leave)

def jump (s : Sweep) (tag : Nat) : Coeff :=
  let v := (s.source (tag / 2)).coeff
  if tag % 2 = 0 then v else -v

def knotTag (s : Sweep) (j k : Nat) := ((s.knot j).refs[k]?).getD (2*s.count)

def checkPosition (s : Sweep) (tag : Nat) : Bool :=
  let pos := s.position tag
  decide (pos.1 < s.knots ∧ pos.2 < (s.knot pos.1).refs.length ∧ s.knotTag pos.1 pos.2 = tag)

def checkSource (s : Sweep) (i : Nat) : Bool :=
  let p := s.source i
  decide (p.lo < p.hi) && s.checkPosition (2*i) && s.checkPosition (2*i+1)

def checkReference (s : Sweep) (j k : Nat) : Bool :=
  let tag := s.knotTag j k
  decide (tag<2*s.count ∧ s.position tag = (j,k))

def sumJumps (s : Sweep) (j : Nat) : Coeff := ((s.knot j).refs.map s.jump).sum

def checkKnot (s : Sweep) (j : Nat) : Bool :=
  (List.range (s.knot j).refs.length).all (s.checkReference j) &&
    decide ((if j=0 then 0 else (s.knot (j-1)).coeff) + s.sumJumps j = (s.knot j).coeff)

structure Valid (s : Sweep) : Prop where
  sources : ∀ i<s.count, s.checkSource i
  events : ∀ j<s.knots, s.checkKnot j

abbrev Index (s : Sweep) := (j : Fin s.knots) × Fin (s.knot j.val).refs.length

private theorem pos_ok (s : Sweep) (v : s.Valid) (t : Fin (2*s.count)) :
    (s.position t.val).1 < s.knots ∧ (s.position t.val).2 < (s.knot (s.position t.val).1).refs.length ∧
      s.knotTag (s.position t.val).1 (s.position t.val).2 = t.val := by
  have hi : t.val/2 < s.count := by omega
  have h := v.sources _ hi
  simp only [checkSource,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases (show t.val = 2*(t.val/2) ∨ t.val = 2*(t.val/2)+1 by omega) with he|he
  · exact of_decide_eq_true (show s.checkPosition t.val from he ▸ h.1.2)
  · exact of_decide_eq_true (show s.checkPosition t.val from he ▸ h.2)

private theorem ref_ok (s : Sweep) (v : s.Valid) (x : s.Index) :
    s.knotTag x.1.val x.2.val < 2*s.count ∧ s.position (s.knotTag x.1.val x.2.val) = (x.1.val,x.2.val) := by
  have h := v.events x.1.val x.1.isLt
  simp only [checkKnot,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  exact of_decide_eq_true (h.1 x.2.val x.2.isLt)

private def incidence (s : Sweep) (v : s.Valid) : Fin (2*s.count) ≃ s.Index where
  toFun t := ⟨⟨(s.position t.val).1,(pos_ok s v t).1⟩,⟨(s.position t.val).2,(pos_ok s v t).2.1⟩⟩
  invFun x := ⟨s.knotTag x.1.val x.2.val,(ref_ok s v x).1⟩
  left_inv t := Fin.ext (pos_ok s v t).2.2
  right_inv x := by
    obtain ⟨j,k⟩ := x
    have eq := (ref_ok s v ⟨j,k⟩).2
    apply Sigma.ext (Fin.ext (congrArg Prod.fst eq))
    apply (Fin.heq_ext_iff ?_).mpr (congrArg Prod.snd eq)
    exact congrArg (fun n : ℕ => (s.knot n).refs.length) (congrArg Prod.fst eq)

def activeCoeff (s : Sweep) (i k : Nat) : Coeff :=
  let p := s.source i
  if p.lo≤k ∧ k<p.hi then p.coeff else 0

private def tags (n : Nat) : Fin n × Fin 2 ≃ Fin (2*n) where
  toFun p := ⟨2*p.1.val+p.2.val,by have := p.1.isLt; have := p.2.isLt; omega⟩
  invFun p := (⟨p.val/2,by have := p.isLt; omega⟩,⟨p.val%2,Nat.mod_lt _ (by decide)⟩)
  left_inv p := by apply Prod.ext <;> apply Fin.ext <;> dsimp <;> have := p.2.isLt <;> omega
  right_inv p := by apply Fin.ext; dsimp; omega

private theorem source_jumps (s : Sweep) (v : s.Valid) (k : Nat) :
    ∑ i : Fin s.count, s.activeCoeff i.val k =
      ∑ t : Fin (2*s.count), (if (s.position t.val).1 ≤ k then s.jump t.val else 0) := by
  rw [← (tags s.count).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two]
  have lo := v.sources i.val i.isLt
  simp only [checkSource,Bool.and_eq_true,decide_eq_true_eq] at lo
  have below := lo.1.1
  change s.activeCoeff i.val k = (if (s.position (2*i.val+0)).1≤k then s.jump (2*i.val+0) else 0) +
    (if (s.position (2*i.val+1)).1≤k then s.jump (2*i.val+1) else 0)
  simp only [position,jump,activeCoeff,Nat.add_zero]
  have div0 : 2*i.val/2=i.val := by omega
  have div1 : (2*i.val+1)/2=i.val := by omega
  have mod0 : 2*i.val%2=0 := by omega
  have mod1 : (2*i.val+1)%2≠0 := by omega
  simp only [div0,div1,mod0,ite_true,ite_eq_right mod1]
  split_ifs <;> simp_all <;> omega

private theorem knot_sum (s : Sweep) (j : Fin s.knots) :
    (∑ k : Fin (s.knot j.val).refs.length, s.jump (s.knotTag j.val k.val)) = s.sumJumps j.val := by
  rw [← Fin.sum_ofFn,sumJumps]
  congr 1
  simp [knotTag]

private theorem source_prefix (s : Sweep) (v : s.Valid) (k : Nat) (hk : k<s.knots) :
    ∑ i : Fin s.count, s.activeCoeff i.val k = ∑ j ∈ range (k+1),s.sumJumps j := by
  rw [source_jumps s v k,← (s.incidence v).symm.sum_comp,Fintype.sum_sigma]
  trans ∑ j : Fin s.knots, (if j.val≤k then s.sumJumps j.val else 0)
  · apply sum_congr rfl
    intro j _
    by_cases hj : j.val ≤ k
    · rw [ite_eq_left hj,← knot_sum s j]
      apply sum_congr rfl
      intro x _
      have h := congrArg Prod.fst (ref_ok s v ⟨j,x⟩).2
      change (if (s.position (s.knotTag j.val x.val)).1≤k then _ else 0) = _
      rw [h,ite_eq_left hj]; rfl
    · rw [ite_eq_right hj]
      apply sum_eq_zero
      intro x _
      have h := congrArg Prod.fst (ref_ok s v ⟨j,x⟩).2
      change (if (s.position (s.knotTag j.val x.val)).1≤k then _ else 0) = _
      rw [h,ite_eq_right hj]
  · rw [Finset.sum_fin_eq_sum_range]
    trans ∑ j ∈ range s.knots, (if j≤k then s.sumJumps j else 0)
    · apply sum_congr rfl
      intro j hj
      rw [dite_eq_left (mem_range.mp hj)]
    have eq : (range s.knots).filter (fun i => i≤k) = range (k+1) := by
      ext i; simp only [mem_filter,mem_range]; omega
    rw [← Finset.sum_filter,eq]

/-- The coefficient stored after each knot equals the sum of the original
coefficients of all active intervals, with their source multiplicities. -/
theorem native_total (s : Sweep) (v : s.Valid) (k : Nat) (hk : k<s.knots) :
    ∑ i : Fin s.count, s.activeCoeff i.val k = (s.knot k).coeff := by
  rw [source_prefix s v k hk]
  induction k with
  | zero =>
    have check := v.events 0 hk
    simp only [checkKnot,Bool.and_eq_true,decide_eq_true_eq] at check
    simpa using check.2
  | succ k ih =>
    have check := v.events (k+1) hk
    simp only [checkKnot,Bool.and_eq_true,decide_eq_true_eq,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel] at check
    rw [sum_range_succ,ih (by omega)]
    exact check.2


def Checked (p : Nat → Bool) (lo hi : Nat) : Prop := ∀ i, lo≤i → i<hi → p i

theorem checked_range (p : Nat → Bool) (lo n : Nat) (ok : (List.range' lo n).all p) : Checked p lo (lo+n) :=
  fun i l h => List.all_eq_true.mp ok i (List.mem_range'_1.mpr ⟨l,h⟩)

theorem Checked.join {p : Nat → Bool} {lo mid hi : Nat} (a : Checked p lo mid) (b : Checked p mid hi) :
    Checked p lo hi := fun i l h => if hm : i<mid then a i l hm else b i (by omega) h

end Sweep
end DistinctCycleLengths.V2K14.Ledger.FixedProfile
