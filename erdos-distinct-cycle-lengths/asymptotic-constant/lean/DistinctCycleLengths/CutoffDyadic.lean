module

public import DistinctCycleLengths.CutoffTime
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! Grouping three binary intervals gives times 1,8,64,... and exact
thresholds proportional to 1,1/2,1/4,... . This makes the quarter-power
estimate a finite geometric calculation, including every error constant. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset
open scoped BigOperators

noncomputable section

def epoch (k s : ℝ) (j : ℕ) : ℝ := 8^j/(s^3*k)
def duration (k s : ℝ) : ℕ → ℝ
  | 0 => epoch k s 0
  | j+1 => 7*epoch k s j
def threshold (k s : ℝ) : ℕ → ℝ
  | 0 => k*s
  | j+1 => k*s/2^j

theorem duration_pos {k s : ℝ} (kp : 0<k) (sp : 0<s) (i : ℕ) : 0 < duration k s i := by
  cases i <;> simp only [duration,epoch] <;> positivity

theorem threshold_pos {k s : ℝ} (kp : 0<k) (sp : 0<s) (i : ℕ) : 0 < threshold k s i := by
  cases i <;> simp only [threshold] <;> positivity

theorem epoch_sum (k s : ℝ) (j : ℕ) : ∑ i ∈ range (j+1), duration k s i = epoch k s j := by
  induction j with
  | zero => simp [duration]
  | succ j ih =>
    rw [sum_range_succ,ih]; simp only [duration,epoch,pow_succ]; ring

theorem epoch_loss {k s : ℝ} (kp : 0<k) (sp : 0<s) (c : ℝ) (j : ℕ) :
    (4*c/(threshold k s (j+1))^2 + 4*duration k s (j+1)*threshold k s (j+1)/k^2) *
    (1/epoch k s j) = (4*c+28)*s/k*(1/(2:ℝ))^j := by
  have power : (8:ℝ)^j = ((2:ℝ)^j)^3 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  simp only [threshold,duration,epoch,power,one_div,inv_pow]
  field_simp
  ring

theorem terminal_epoch {k s η : ℝ} (kp : 0<k) (_sp : 0<s) (ep : 0<η) :
    ∃ j : ℕ, 3/k*(1/epoch k s j) < η := by
  obtain ⟨j,h⟩ := pow_unbounded_of_one_lt (3*s^3/η) (by norm_num : (1:ℝ)<8)
  refine ⟨j,?_⟩
  unfold epoch
  field_simp at h ⊢
  nlinarith [mul_pos kp (sub_pos.mpr h)]

theorem dyadic_budget {k s c : ℝ} (kp : 0<k) (sp : 0<s) (cn : 0 ≤ c) (J : ℕ → ℝ)
    (start : J 0-2*duration k s 0*s^4 ≤ J 1)
    (step : ∀ j, J (j+1)-(4*c/(threshold k s (j+1))^2 +
      4*duration k s (j+1)*threshold k s (j+1)/k^2)*(1/epoch k s j) ≤ J (j+2)) (j : ℕ) :
    J 0 - (8*c+58)*s/k ≤ J (j+1) := by
  let a := (4*c+28)*s/k
  have first : 2*duration k s 0*s^4 = 2*s/k := by simp [duration,epoch]; field_simp
  rw [first] at start
  have partialSum (j) : J 0 - 2*s/k - a*(∑ i ∈ range j,(1/(2:ℝ))^i) ≤ J (j+1) := by
    induction j with
    | zero => simpa using start
    | succ j ih =>
      have next := step j
      rw [epoch_loss kp sp] at next
      rw [sum_range_succ,mul_add]
      change J (j+1) - a * _ ≤ _ at next
      linarith
  have geom := geom_sum_mul_neg (1/(2:ℝ)) j
  have bound : ∑ i ∈ range j,(1/(2:ℝ))^i ≤ 2 := by
    norm_num at geom
    nlinarith [show (0:ℝ) ≤ (1/2:ℝ)^j by positivity]
  have fee := mul_le_mul_of_nonneg_left bound (show 0≤a by dsimp [a]; positivity)
  calc
    _ = J 0-2*s/k-a*2 := by dsimp [a]; ring
    _ ≤ _ := (sub_le_sub_left fee _).trans (partialSum j)

end
end DistinctCycleLengths.Mesh.Cutoff
