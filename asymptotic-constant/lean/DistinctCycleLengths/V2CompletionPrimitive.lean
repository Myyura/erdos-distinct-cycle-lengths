module
public import DistinctCycleLengths.V2CompletionProfit
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact primitive used in integrating the K14 completion profit on its
long and short bins. Adjacent formulas agree at each breakpoint. -/
@[expose] public section
namespace DistinctCycleLengths.V2Completion
open Set Real MeasureTheory
noncomputable section

def knot (j : ℕ) : ℝ := 2*((j:ℝ)+1)/3
def binValue (j : ℕ) (t : ℝ) := (2+2*(j:ℝ)/3-t)/2^j
def binPrimitive (j : ℕ) (t : ℝ) :=
  22/9+(-4/3+4*(t-knot j)/3-(t-knot j)^2/2)/2^j
def completionValue (t : ℝ) := binValue (stationCount t) t
def completionPrimitive (t : ℝ) := binPrimitive (stationCount t) t

theorem binPrimitive_zero (t : ℝ) : binPrimitive 0 t = 2*t-t^2/2 := by
  simp [binPrimitive,knot]; ring

theorem adjoining (j : ℕ) :
    binValue j (knot (j+1)) = binValue (j+1) (knot (j+1)) ∧
    binPrimitive j (knot (j+1)) = binPrimitive (j+1) (knot (j+1)) := by
  unfold binValue binPrimitive knot
  push_cast
  rw [pow_succ]
  constructor <;> ring

private theorem bin_index {j : ℕ} {t : ℝ} (lo : j=0 ∨ knot j ≤ t) (hi : t < knot (j+1)) :
    stationCount t = j := by
  have h₁ : ⌊3*t/2⌋₊ < j+2 := (Nat.floor_lt' (by omega)).mpr (by unfold knot at hi; push_cast at *; linarith)
  rcases lo with rfl|lo
  · unfold stationCount; omega
  · have h₂ : j+1 ≤ ⌊3*t/2⌋₊ := by
      apply Nat.le_floor
      unfold knot at lo; push_cast; linarith
    unfold stationCount; omega

theorem index_knot (j : ℕ) : stationCount (knot (j+1)) = j+1 :=
  bin_index (Or.inr le_rfl) (by unfold knot; push_cast; linarith)

theorem values_on_bin {j : ℕ} {t : ℝ} (lo : j=0 ∨ knot j ≤ t) (hi : t ≤ knot (j+1)) :
    completionValue t = binValue j t ∧ completionPrimitive t = binPrimitive j t := by
  rcases lt_or_eq_of_le hi with h|rfl
  · simp [completionValue,completionPrimitive,bin_index lo h]
  · simpa only [completionValue,completionPrimitive,index_knot] using
      And.intro (adjoining j).1.symm (adjoining j).2.symm

theorem bin_derivative (j : ℕ) (t : ℝ) : HasDerivAt (binPrimitive j) (binValue j t) t := by
  have dz := (hasDerivAt_id t).sub_const (knot j)
  have d₁ := ((dz.const_mul 4).div_const 3).const_add (-(4:ℝ)/3)
  have d₂ := (dz.pow 2).div_const 2
  convert (((d₁.sub d₂).div_const ((2:ℝ)^j)).const_add (22/9)) using 1
  · funext u; simp [binPrimitive]
  · simp [binValue,knot]; ring

theorem integral_on_bin {j : ℕ} {a b : ℝ} (ab : a ≤ b) (lo : j=0 ∨ knot j ≤ a)
    (hi : b ≤ knot (j+1)) :
    (∫ t in a..b, completionValue t) = completionPrimitive b - completionPrimitive a := by
  have h (t : ℝ) (ht : t ∈ Icc a b) := values_on_bin
    (lo.imp_right (fun h => h.trans ht.1)) (ht.2.trans hi)
  have eq := intervalIntegral.integral_congr (μ := volume) (f := completionValue) (g := binValue j)
    (by rw [uIcc_of_le ab]; exact fun t ht => (h t ht).1)
  rw [eq,(h b ⟨ab,le_rfl⟩).2,(h a ⟨le_rfl,ab⟩).2]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => bin_derivative j t)
    ((show Continuous (binValue j) by unfold binValue; fun_prop).intervalIntegrable ..)

private theorem integrable_on_bin {j : ℕ} {a b : ℝ} (ab : a ≤ b) (lo : j=0 ∨ knot j ≤ a)
    (hi : b ≤ knot (j+1)) : IntervalIntegrable completionValue volume a b := by
  have c : Continuous (binValue j) := by unfold binValue; fun_prop
  apply (c.continuousOn.congr ?_).intervalIntegrable
  intro t ht
  rw [uIcc_of_le ab] at ht
  exact (values_on_bin (lo.imp_right (fun h => h.trans ht.1)) (ht.2.trans hi)).1

/-- The primitive difference gives the credit on any interval, including one
crossing several changes in the number of stations. -/
theorem completion_integral (a b : ℝ) (ab : a ≤ b) :
    (∫ t in a..b, completionValue t) = completionPrimitive b-completionPrimitive a := by
  have upto (n : ℕ) : ∀ x y : ℝ, x ≤ y → y ≤ knot (n+1) →
      IntervalIntegrable completionValue volume x y ∧
      (∫ t in x..y, completionValue t) = completionPrimitive y-completionPrimitive x := by
    induction n with
    | zero => exact fun x y xy hi => ⟨integrable_on_bin xy (Or.inl rfl) hi,integral_on_bin xy (Or.inl rfl) hi⟩
    | succ n ih =>
      intro x y xy hi
      by_cases h_y : y ≤ knot (n+1)
      · exact ih _ _ xy h_y
      have y_hi := le_of_not_ge h_y
      by_cases h_x : knot (n+1) ≤ x
      · exact ⟨integrable_on_bin xy (Or.inr h_x) hi,integral_on_bin xy (Or.inr h_x) hi⟩
      have left := ih _ _ (le_of_not_ge h_x) le_rfl
      have right := integrable_on_bin y_hi (Or.inr le_rfl) hi
      refine ⟨left.1.trans right,?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals left.1 right,left.2,
        integral_on_bin y_hi (Or.inr le_rfl) hi]
      ring
  obtain ⟨n,hn⟩ := exists_nat_gt (3*b/2)
  exact (upto n a b ab (by unfold knot; push_cast; linarith)).2

end
end DistinctCycleLengths.V2Completion
