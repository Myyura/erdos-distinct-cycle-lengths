module
public import DistinctCycleLengths.RateLogScale
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Stage masses and the uniform first-moment tail used to choose the
last early stage before choosing the mesh denominator. -/
@[expose] public section
namespace DistinctCycleLengths.RateOrders
open Finset Filter
open scoped Topology

noncomputable def stageWeight (j : ℕ) := (1-Real.exp (-1)) * Real.exp (-(j:ℝ))

theorem weight_nonneg (j) : 0≤stageWeight j :=
  mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))) (Real.exp_nonneg _)

theorem weight_sum (J : ℕ) : (∑ j ∈ range J, stageWeight j) = 1-Real.exp (-(J:ℝ)) := by
  induction J with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,ih]
    simp only [stageWeight,Nat.cast_add_one,neg_add_rev,Real.exp_add]
    ring

/-- The total weighted tail is small for every terminal stage count, with
one choice of the threshold depending on D alone. -/
theorem weight_tail {D : ℝ} (hp : 0<D) : ∃ e : ℕ, 1≤e ∧ ∀ J,
    (∑ j ∈ (range J).filter (fun j => e≤j), ((j:ℝ)+1)*stageWeight j) ≤ 1/D := by
  let r := Real.exp (-1)
  have rp : 0<r := Real.exp_pos _
  have rl : r<1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let f (j : ℕ) := ((j:ℝ)+1)*stageWeight j
  have expansion (j : ℕ) : f j = (1-r)*((j:ℝ)*r^j + r^j) := by
    have pow : r^j = Real.exp (-(j:ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    dsimp [f,stageWeight]; rw [← pow]; dsimp [r]; ring
  have sm : Summable f := by
    have x := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖r‖ < 1 by simpa [abs_of_pos rp] using rl)
    have y := summable_geometric_of_lt_one rp.le rl
    simp only [pow_one] at x
    exact ((x.add y).mul_left (1-r)).congr (fun i => (expansion i).symm)
  have nonneg (i) : 0≤f i := mul_nonneg (by positivity) (weight_nonneg i)
  have low := sm.hasSum.tendsto_sum_nat.eventually_const_lt
    (sub_lt_self (∑' j,f j) (div_pos zero_lt_one hp))
  obtain ⟨e,he,lower⟩ := ((eventually_ge_atTop 1).and low).exists
  refine ⟨e,he,fun J => ?_⟩
  let s := (range J).filter (fun j => e≤j)
  have dis : Disjoint (range e) s := disjoint_left.mpr fun i hi hs =>
    (not_le_of_gt (mem_range.mp hi)) (mem_filter.mp hs).2
  have upper := sum_le_hasSum (range e ∪ s) (fun i _ => nonneg i) sm.hasSum
  rw [sum_union dis] at upper
  change ∑ i ∈ s, f i ≤ _
  linarith only [upper,lower]

end DistinctCycleLengths.RateOrders
