module

public import DistinctCycleLengths.MeshGeometric
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-! Finite time steps for independent exponential deletion clocks. Bernoulli
survival with parameter exp(-Δx) is exact at every grid time. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset
open scoped Classical BigOperators
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

def bern (p : ℝ) (keep : Bool) := if keep then p else 1-p
def clockMass (p : E → ℝ) (x : E → Bool) := ∏ e, bern (p e) (x e)

theorem bern_sum (p : ℝ) : ∑ x : Bool, bern p x = 1 := by simp [bern]

omit [DecidableEq E] in
theorem clock_nonneg {p : E → ℝ} (h₀ : ∀ e, 0 ≤ p e) (h₁ : ∀ e, p e ≤ 1) (x : E → Bool) :
    0 ≤ clockMass p x := by
  apply prod_nonneg
  intro e _; cases x e <;> simp [bern,h₀ e,h₁ e]

theorem clock_tests (p : E → ℝ) (f : E → Bool → ℝ) :
    (∑ x : E → Bool, clockMass p x * ∏ e, f e (x e)) = ∏ e, ∑ a : Bool, bern (p e) a * f e a := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun x _ => (prod_mul_distrib ..).symm

theorem clock_total (p : E → ℝ) : ∑ x, clockMass p x = 1 := by
  simpa [bern] using clock_tests p (fun _ _ => 1)

theorem clock_drop (p : E → ℝ) (e : E) :
    (∑ x : E → Bool, if x e = false then clockMass p x else 0) = 1-p e := by
  have test := clock_tests p (fun i a => if i=e then (if a=false then 1 else 0) else 1)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_irrel,bern_sum] at test
  simpa [bern] using test

/-- Probability that no selected edge has failed during the step. -/
theorem clock_survive (p : E → ℝ) (S : Finset E) :
    (∑ x : E → Bool, if ∀ e ∈ S, x e = true then clockMass p x else 0) = ∏ e ∈ S, p e := by
  let f (i : E) (a : Bool) : ℝ := if i ∈ S then (if a=true then 1 else 0) else 1
  have outcome (x : E → Bool) :
      clockMass p x * ∏ i, f i (x i) = if ∀ i ∈ S, x i=true then clockMass p x else 0 := by
    by_cases h : ∀ i ∈ S, x i=true
    · have all (i) : f i (x i)=1 := by by_cases hi : i ∈ S <;> simp [f,hi,h]
      simp only [all,prod_const_one,mul_one]
      split <;> tauto
    · have fails := h
      push Not at fails
      obtain ⟨i,hi,fail⟩ := fails
      have zero := prod_eq_zero (s := univ) (f := fun i => f i (x i)) (mem_univ i) (by simp [f,hi,fail])
      simp [zero,h]
  have single (i) : ∑ a, bern (p i) a * f i a = if i ∈ S then p i else 1 := by
    by_cases hi : i ∈ S <;> simp [bern,f,hi]
  have eq := clock_tests p f
  simp_rw [outcome,single] at eq
  simpa using eq

def survival (dt : ℝ) (w : E → ℝ) (e : E) := Real.exp (-dt*w e)

omit [Fintype E] [DecidableEq E] in
theorem step_failure_le {dt : ℝ} (w : E → ℝ) (e : E) :
    1-survival dt w e ≤ dt*w e := by
  have := Real.add_one_le_exp (-dt*w e)
  dsimp [survival]; linarith

omit [Fintype E] [DecidableEq E] in
theorem survival_product (dt : ℝ) (w : E → ℝ) (S : Finset E) :
    ∏ e ∈ S, survival dt w e = Real.exp (-dt*(∑ e ∈ S,w e)) := by simp [survival,← Real.exp_sum,mul_sum]

theorem clock_history (dt : ℝ) (w : E → ℝ) (i : ℕ) (S : Finset E) :
    (∑ x : Fin i × E → Bool,
      if ∀ a ∈ (univ : Finset (Fin i)) ×ˢ S, x a=true
      then clockMass (fun a => survival dt w a.2) x else 0) =
      Real.exp (-(i:ℝ)*dt*(∑ e ∈ S, w e)) := by
  rw [clock_survive,prod_product]
  simp only [survival_product,prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul]
  congr 1
  ring

end
end DistinctCycleLengths.Mesh.Cutoff
