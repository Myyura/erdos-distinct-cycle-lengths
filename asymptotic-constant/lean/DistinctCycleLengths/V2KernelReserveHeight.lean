module
public import DistinctCycleLengths.V2KernelReserveRows
public import DistinctCycleLengths.V2KernelReserveArithmetic

/-! The two-term logarithm lower bound has an integer numerator and
denominator on the dyadic interval. This form avoids evaluating
rational logarithm bounds separately inside each proof. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.ReserveRows
open Finset
set_option backward.isDefEq.respectTransparency false

theorem lowerHeight_le (d x : ℕ) (hd : 0<d) (mass : ReserveArithmetic.massOK d x) :
    (ReserveArithmetic.lowerHeight d x:ℤ)≤floorScore d (0,x) := by
  simp only [ReserveArithmetic.massOK,Bool.and_eq_true,decide_eq_true_eq] at mass
  let s := ReserveArithmetic.shift d x
  let u := 2^s*x
  let a := d-u
  let b := d+u
  have hx : 0<x := mass.1.1
  have hdq : (0:ℚ)<d := by exact_mod_cast hd
  have hxq : (0:ℚ)<x := by exact_mod_cast hx
  have hu : 0<u := Nat.mul_pos (by positivity) hx
  have hband : u≤d := mass.2
  have ha : (a:ℚ)=d-u := Nat.cast_sub hband
  have hb : (b:ℚ)=d+u := Nat.cast_add _ _
  have bu : (u:ℚ)=(2:ℚ)^s*x := by simp [u]
  have bpos : (0:ℚ)<b := by rw [hb,bu]; positivity
  let num := 1000000*x*(7*(10903+5097*s)*b^3+101940*a*b^2+33980*a^3)
  have bound : ((ReserveArithmetic.lowerHeight d x:ℕ):ℚ)≤(num:ℚ)/(42000*d*b^3) := by
    apply (le_div_iff₀ (by positivity : (0:ℚ)<42000*d*b^3)).mpr
    exact_mod_cast (Nat.div_mul_le_self num (42000*d*b^3))
  apply Int.le_floor.mpr
  push_cast
  apply bound.trans_eq
  have v : (((2:ℚ)^s*(x/d))⁻¹-1)/(((2:ℚ)^s*(x/d))⁻¹+1)=a/b := by
    rw [ha,hb,bu]
    field_simp
  change (num:ℚ)/(42000*d*b^3)=1000000*finiteEntropyLower (x/d) s
  unfold finiteEntropyLower unitLogLower logPartial
  rw [v]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  dsimp [num]
  push_cast
  field_simp
  ring

theorem scoreOK_of_integer (m n d : ℕ) (rs : List (ℕ × ℕ)) (hd : 0<d)
    (mass : rs.all (fun p => ReserveArithmetic.massOK d p.2))
    (ok : ReserveArithmetic.scoreOK m n d rs) : scoreOK m n d rs := by
  change decide _=true
  apply decide_eq_true
  simp only [ReserveArithmetic.scoreOK,decide_eq_true_eq] at ok
  have inc :
      (rs.map (fun p => (ReserveArithmetic.lowerHeight d p.2:ℤ))).sum≤(rs.map (floorScore d)).sum := by
    rw [list_sum,list_sum]
    exact sum_le_sum (fun i _ => lowerHeight_le d rs[i].2 hd ((List.all_eq_true.mp mass) _ (by simp)))
  exact ok.trans (mul_le_mul_of_nonneg_left inc (by norm_num))

end DistinctCycleLengths.V2.TwoState.Hull.ReserveRows
