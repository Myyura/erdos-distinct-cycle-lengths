module
public import DistinctCycleLengths.PaperRateTheorem
import all DistinctCycleLengths.StrictDeficit

/-! The explicit all-orders bound in the revised Theorem 1.2. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open DistinctCycleLengths SimpleGraph
open scoped Classical

/-- The revised limit statement, spelling out the least upper bound of the
finite connected admissible simple-graph ratios. -/
theorem theorem_1_1 : Paper.limitFormula ∧ IsLUB seedRatios sharpCoefficient :=
  ⟨DistinctCycleLengths.theorem_1_1, isLUB_csSup ⟨0,zero_mem_seedRatios⟩ seeds_bddAbove⟩

private theorem augmented_sq (n : ℕ) (hn : 1 ≤ n) :
    ((extremalEdges n : ℝ) - n + 3)^2 ≤ sharpCoefficient^2 * (extremalEdges n + 3) := by
  let := Fin.pos_iff_nonempty.mp (show 0 < n by omega)
  obtain ⟨G,hd,hm⟩ := extremal_attained n
  have hc := extremal_connected hd hm
  have hr := rank_eq_of_connected hc
  rw [hm] at hr
  by_cases hp : 0 < rank G
  · have h := (div_le_iff₀ (Real.sqrt_pos.mpr (show (0 : ℝ) < edgeCount G + 3 by positivity))).mp
        (DistinctCycleLengths.augmented G hc hd hp)
    have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ rank G + 2 by positivity) h 2
    rw [mul_pow, Real.sq_sqrt (by positivity), hm, hr] at hsq
    linarith only [hsq]
  · have hz : rank G = 0 := by omega
    rw [hz, Nat.cast_zero] at hr
    have htwo := pow_le_pow_left₀ (Real.sqrt_nonneg 2) sqrt_two_le_coefficient 2
    rw [Real.sq_sqrt (by norm_num)] at htwo
    have hcost : (2:ℝ) * (extremalEdges n + 3) ≤ sharpCoefficient^2 * (extremalEdges n + 3) :=
      mul_le_mul_of_nonneg_right htwo (by positivity)
    have hx : (extremalEdges n : ℝ) - n + 3 = 2 := by linarith
    rw [hx]
    linarith [Nat.cast_nonneg (α := ℝ) (extremalEdges n)]

/-- Both comparisons in the explicit bound, including orders one and two. -/
theorem explicit_order_bound (n : ℕ) (hn : 1 ≤ n) :
    let P := sharpCoefficient ^ 2
    (extremalEdges n : ℝ) ≤ n - 3 + P / 2 + Real.sqrt (P*n + P^2/4) ∧
      n - 3 + P / 2 + Real.sqrt (P*n + P^2/4) < n + sharpCoefficient * Real.sqrt n := by
  dsimp only
  set C := sharpCoefficient
  have c0 : 0 ≤ C := coefficient_bounds.1
  have c2 : C ≤ 2 := coefficient_bounds.2
  have ns : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have sqP : C^2 ≤ 4 := by nlinarith [mul_nonneg c0 (sub_nonneg.mpr c2)]
  constructor
  · have hs := augmented_sq n hn
    change ((extremalEdges n : ℝ) - n + 3)^2 ≤ C^2 * (extremalEdges n + 3) at hs
    have hr := Real.le_sqrt_of_sq_le
      (show ((extremalEdges n : ℝ) - n + 3 - C^2/2)^2 ≤ C^2*n + (C^2)^2/4 by
        nlinarith only [hs])
    linarith only [hr]
  · have hcube : C^2 ≤ 2*C := by nlinarith [mul_nonneg c0 (sub_nonneg.mpr c2)]
    have hfour : (C^2)^2 ≤ 4 * C^2 :=
      by nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.mpr sqP)]
    have hnC := mul_le_mul_of_nonneg_left ns c0
    have hroot : Real.sqrt (C^2*n + (C^2)^2/4) < C*Real.sqrt n + 1 := by
      apply (Real.sqrt_lt' (by positivity)).mpr
      have eqn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
      calc
        C^2*n + (C^2)^2/4 < C^2*n + 2*(C*Real.sqrt n) + 1 := by
          nlinarith only [hfour,hcube,hnC]
        _ = (C*Real.sqrt n + 1)^2 := by rw [add_sq, mul_pow, eqn]; ring
    linarith only [hroot,sqP]

/-- The revised Theorem 1.2, with the v1 rate and the new all-orders formula. -/
theorem theorem_1_2 : Paper.prescribedOrderRate ∧ ∀ n : ℕ, 1 ≤ n →
    let P := sharpCoefficient ^ 2
    (extremalEdges n : ℝ) ≤ n - 3 + P / 2 + Real.sqrt (P*n + P^2/4) ∧
      n - 3 + P / 2 + Real.sqrt (P*n + P^2/4) < n + sharpCoefficient * Real.sqrt n :=
  ⟨DistinctCycleLengths.theorem_1_2, explicit_order_bound⟩

end DistinctCycleLengths.V2
