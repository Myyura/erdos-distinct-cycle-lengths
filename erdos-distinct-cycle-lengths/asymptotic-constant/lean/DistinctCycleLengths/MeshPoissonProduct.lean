module

public import DistinctCycleLengths.MeshPoisson
public import Mathlib.Algebra.Polynomial.BigOperators

/-! Exact probabilities of every cycle slot strictly below the tail atom.
The polynomial on a subset of edges is its probability-generating polynomial. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Poisson
open Finset Polynomial
open scoped BigOperators Classical Polynomial
noncomputable section

def lawPoly (B : ℕ) (r : ℝ) : ℝ[X] :=
  ∑ a : Fin (B+1), monomial a.val (capped r a)

theorem coeff_law {j B : ℕ} (hj : j < B) (r : ℝ) :
    (lawPoly B r).coeff j = mass r j := by
  let a : Fin (B+1) := ⟨j,by omega⟩
  rw [lawPoly,finsetSum_coeff,sum_eq_single a]
  · simp [a,capped,hj.ne]
  · intro b _ h; simp [coeff_monomial,show b.val ≠ j from fun eq => h (Fin.ext eq)]
  · simp

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem coeff_product {j B : ℕ} (hj : j < B) (r : I → ℝ) (S : Finset I) :
    (∏ i ∈ S, lawPoly B (r i)).coeff j = mass (∑ i ∈ S, r i) j := by
  induction S using Finset.induction_on generalizing j with
  | empty =>
    rcases j with _|j <;> simp [mass,coeff_one]
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← convolution]
    apply sum_congr rfl
    intro q hq
    have hle : q ≤ j := by simpa using hq
    rw [coeff_law (lt_of_le_of_lt hle hj),ih (by omega : j-q < B)]

theorem subset_slot {j B : ℕ} (hj : j < B) (r : I → ℝ) (S : Finset I) :
    (∑ x : I → Fin (B+1), if ∑ i ∈ S, (x i).val = j then joint r x else 0) =
      mass (∑ i ∈ S, r i) j := by
  let pos (i : I) (a : Fin (B+1)) := if i ∈ S then a.val else 0
  let f (i : I) (a : Fin (B+1)) := (monomial (pos i a) (capped (r i) a) : ℝ[X])
  have fac (i : I) : (∑ a : Fin (B+1), f i a) = if i ∈ S then lawPoly B (r i) else 1 := by
    by_cases hi : i ∈ S
    · simp [f,pos,hi,lawPoly]
    · simp [f,pos,hi,monomial_zero_left,← map_sum,capped_total]
  have product (x : I → Fin (B+1)) :
      (∏ i, f i (x i)) = monomial (∑ i ∈ S, (x i).val) (joint r x) := by
    simp only [f,← C_mul_X_pow_eq_monomial,prod_mul_distrib,← map_prod,prod_pow_eq_pow_sum]
    have h : (∑ i, pos i (x i)) = ∑ i ∈ S, (x i).val := by simp [pos]
    rw [h]; rfl
  have eq := Fintype.prod_sum f
  simp_rw [fac,product] at eq
  simp only [← prod_filter,filter_mem_eq_inter,univ_inter] at eq
  have key := congrArg (fun p : ℝ[X] => p.coeff j) eq
  rw [coeff_product hj,finsetSum_coeff] at key
  simpa only [coeff_monomial] using key.symm

end
end DistinctCycleLengths.Mesh.Poisson
