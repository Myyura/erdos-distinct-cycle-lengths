module

public import DistinctCycleLengths.MeshSubdivision
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Pi

/-! A finite geometric distribution for fourfold subdivision. The last
atom absorbs the tail. All weights, means and product laws are finite. -/

@[expose] public section

namespace DistinctCycleLengths.Mesh

open Finset
open scoped BigOperators

/-- The length takes values 1 through B+1. -/
def duration {B : ℕ} (a : Fin (B+1)) : ℕ := a.val + 1

noncomputable def geomMass {B : ℕ} (a : Fin (B+1)) : ℝ :=
  (1/2 : ℝ) ^ (if a.val = B then B else duration a)

theorem geomMass_nonneg {B : ℕ} (a : Fin (B+1)) : 0 ≤ geomMass a := by
  unfold geomMass
  positivity

theorem sum_geomMass (B : ℕ) : ∑ a : Fin (B+1), geomMass a = 1 := by
  have h (m : ℕ) : (∑ j ∈ range m, (1/2 : ℝ) ^ (j+1)) + (1/2 : ℝ)^m = 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, pow_succ]; linarith
  rw [Fin.sum_univ_castSucc]
  have hb := h B
  rw [← Fin.sum_univ_eq_sum_range] at hb
  simpa [geomMass, duration, Nat.ne_of_lt] using hb

theorem mean_geomMass (B : ℕ) :
    ∑ a : Fin (B+1), geomMass a * duration a = 2 - (1/2 : ℝ)^B := by
  have h (m : ℕ) : (∑ j ∈ range m, (1/2 : ℝ) ^ (j+1) * (j+1)) +
      (1/2 : ℝ)^m * (m+1) = 2 - (1/2 : ℝ)^m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ]
      push_cast
      rw [pow_succ]
      linarith
  rw [Fin.sum_univ_castSucc]
  have hb := h B
  rw [← Fin.sum_univ_eq_sum_range] at hb
  simpa [geomMass, duration, Nat.ne_of_lt] using hb

variable {I : Type*} [Fintype I] [DecidableEq I] {B : ℕ}

/-- Joint probability of the length choices at a finite set of coordinates. -/
noncomputable def jointMass (x : I → Fin (B+1)) : ℝ := ∏ i, geomMass (x i)

omit [DecidableEq I] in
theorem jointMass_nonneg (x : I → Fin (B+1)) : 0 ≤ jointMass x :=
  prod_nonneg (fun _ _ => geomMass_nonneg _)

theorem expectation_product (f : I → Fin (B+1) → ℝ) :
    (∑ x : I → Fin (B+1), jointMass x * ∏ i, f i (x i)) =
      ∏ i, ∑ a : Fin (B+1), geomMass a * f i a := by
  classical
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun x _ => (prod_mul_distrib ..).symm

theorem sum_jointMass : (∑ x : I → Fin (B+1), jointMass x) = 1 := by
  simpa [sum_geomMass] using expectation_product (B := B) (fun (_ : I) _ => (1 : ℝ))

theorem expected_coordinate (i : I) :
    (∑ x : I → Fin (B+1), jointMass x * duration (x i)) = 2 - (1/2 : ℝ)^B := by
  classical
  have h := expectation_product (B := B)
    (fun j : I => fun a => if j = i then (duration a : ℝ) else 1)
  simp only [mul_ite, mul_one, sum_ite_irrel, mean_geomMass, sum_geomMass] at h
  simpa using h

theorem expected_total :
    (∑ x : I → Fin (B+1), jointMass x * ∑ i, (duration (x i) : ℝ)) =
      Fintype.card I * (2 - (1/2 : ℝ)^B) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  simp [expected_coordinate, nsmul_eq_mul, mul_sub]

end DistinctCycleLengths.Mesh
