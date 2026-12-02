module

public import DistinctCycleLengths.MeshDensity
public import DistinctCycleLengths.MeshGeometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A finite product implementation of Poisson rounding. Each coordinate
accumulates the upper tail at B. For slots strictly below B this has the
same probabilities as the ordinary Poisson law, and the mean can only fall. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Poisson
open Finset
open scoped BigOperators Classical
noncomputable section

def mass (r : ℝ) (j : ℕ) : ℝ := Real.exp (-r) * r^j / j.factorial

theorem mass_nonneg {r : ℝ} (hr : 0 ≤ r) (j : ℕ) : 0 ≤ mass r j := by
  unfold mass; positivity

theorem mass_hasSum (r : ℝ) : HasSum (mass r) 1 := by
  convert (NormedSpace.expSeries_div_hasSum_exp r).mul_left (Real.exp (-r)) using 1
  · ext j; simp [mass,mul_div_assoc]
  · simp [← Real.exp_eq_exp_ℝ,← Real.exp_add]

theorem mean_rec (r : ℝ) (j : ℕ) : (↑(j+1) : ℝ) * mass r (j+1) = r * mass r j := by
  simp only [mass,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

theorem mean_hasSum (r : ℝ) : HasSum (fun j : ℕ => (j:ℝ)*mass r j) r := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [mean_rec, sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  simpa using (mass_hasSum r).mul_left r

theorem convolution (a b : ℝ) (j : ℕ) :
    ∑ i ∈ range (j+1), mass a i * mass b (j-i) = mass (a+b) j := by
  have fact (i : ℕ) (hi : i ≤ j) :
      (j.choose i : ℝ) * i.factorial * (j-i).factorial = j.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have term (i : ℕ) (hi : i ∈ range (j+1)) :
      mass a i * mass b (j-i) =
      (Real.exp (-(a+b)) / j.factorial) * (a^i * b^(j-i) * j.choose i) := by
    have eq := fact i (by simpa using hi)
    simp only [mass,neg_add_rev,Real.exp_add]
    field_simp
    linear_combination -(a^i*b^(j-i))*eq
  rw [sum_congr rfl term,← mul_sum,← add_pow]
  unfold mass; ring

def capped {B : ℕ} (r : ℝ) (a : Fin (B+1)) : ℝ :=
  if a.val = B then 1 - ∑ j ∈ range B, mass r j else mass r a.val

theorem capped_nonneg {r : ℝ} (hr : 0 ≤ r) {B} (a : Fin (B+1)) : 0 ≤ capped r a := by
  unfold capped; split
  · exact sub_nonneg.mpr (sum_le_hasSum _ (fun j _ => mass_nonneg hr j) (mass_hasSum r))
  · exact mass_nonneg hr _

theorem capped_total (B : ℕ) (r : ℝ) : ∑ a : Fin (B+1), capped r a = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp [capped,Nat.ne_of_lt,Fin.sum_univ_eq_sum_range]

theorem capped_mean_le {r : ℝ} (hr : 0 ≤ r) (B : ℕ) :
    ∑ a : Fin (B+1), capped r a * a.val ≤ r := by
  have law := (mean_hasSum r).sub ((mass_hasSum r).mul_left (B:ℝ))
  have bound := sum_le_hasSum (range B) (fun j hj =>
    show 0 ≤ j * mass r j - B * mass r j by
      apply sub_nonneg.mpr
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show B ≤ j by simpa using hj)) (mass_nonneg hr _)) law
  simp only [sum_sub_distrib, ← mul_sum,mul_one] at bound
  rw [Fin.sum_univ_castSucc]
  have below (i : Fin B) : capped r i.castSucc = mass r i.val := by
    simp [capped,i.isLt.ne]
  have bottom : (∑ i : Fin B, capped r i.castSucc * (i.castSucc.val:ℝ)) =
      ∑ j ∈ range B, (j:ℝ)*mass r j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (j:ℝ)*mass r j)]
    exact sum_congr rfl (fun i _ => by rw [below]; exact mul_comm ..)
  rw [bottom]
  simp [capped] at *
  linarith

variable {I : Type*} [Fintype I] [DecidableEq I] {B : ℕ}

def joint (r : I → ℝ) (x : I → Fin (B+1)) : ℝ := ∏ i, capped (r i) (x i)

omit [DecidableEq I] in
theorem joint_nonneg {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) (x : I → Fin (B+1)) : 0 ≤ joint r x :=
  prod_nonneg fun i _ => capped_nonneg (hr i) _

theorem joint_test (r : I → ℝ) (f : I → Fin (B+1) → ℝ) :
    (∑ x : I → Fin (B+1), joint r x * ∏ i, f i (x i)) =
      ∏ i, ∑ a : Fin (B+1), capped (r i) a * f i a := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun x _ => (prod_mul_distrib ..).symm

theorem joint_total (r : I → ℝ) : (∑ x : I → Fin (B+1), joint r x) = 1 := by
  simpa [capped_total] using joint_test (B := B) r (fun _ _ => (1:ℝ))

theorem coordinate_mean (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (i : I) :
    (∑ x : I → Fin (B+1), joint r x * (x i).val) ≤ r i := by
  have h := joint_test (B := B) r (fun j a => if j=i then (a.val:ℝ) else 1)
  simp only [mul_ite,mul_one,sum_ite_irrel,capped_total] at h
  exact (show _ = ∑ a : Fin (B+1), capped (r i) a * a.val by simpa using h).le.trans
    (capped_mean_le (hr i) B)

theorem total_mean (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (∑ x : I → Fin (B+1), joint r x * ∑ i, ((x i).val:ℝ)) ≤ ∑ i, r i := by
  simp_rw [mul_sum]; rw [sum_comm]
  exact sum_le_sum fun i _ => coordinate_mean r hr i

end
end DistinctCycleLengths.Mesh.Poisson
