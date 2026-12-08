module
public import DistinctCycleLengths.RateOrders

/-! Group the geometric round probabilities into integer stages and convert
each stage's rank estimate into a single prescribed-order estimate. -/
@[expose] public section
namespace DistinctCycleLengths.RateOrders
open Finset
open scoped Classical

private theorem geom_weight (q : ℝ) (N : ℕ) :
    ∑ i ∈ range N, (1-q)*q^i = 1-q^N := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring

theorem rounds_score {N : ℕ} (hn : 0<N) (f : ℕ → ℝ) (hf : ∀ j,0≤f j) (J : ℕ) :
    (∑ j ∈ range J, stageWeight j * f j) ≤
      ∑ i ∈ range (J*N), ((N:ℝ)⁻¹)*Real.exp (-(N:ℝ)⁻¹)^i*f (i/N) := by
  let h := (N:ℝ)⁻¹
  let q := Real.exp (-h)
  have np : (0:ℝ)<N := Nat.cast_pos.mpr hn
  have q0 : 0≤q := Real.exp_nonneg _
  have lower : 1-q ≤ h := by
    have := Real.add_one_le_exp (-h)
    change 1-Real.exp (-h) ≤ h
    linarith only [this]
  have pn : q^N = Real.exp (-1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [h]
    field_simp
  have roundMass : 1-Real.exp (-1) ≤ ∑ i ∈ range N, h*q^i := by
    rw [← pn,← geom_weight]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right lower (pow_nonneg q0 i)
  induction J with
  | zero => simp
  | succ j ih =>
    simp only [sum_range_succ] at *
    rw [Nat.succ_mul,sum_range_add]
    apply add_le_add ih
    change (1-Real.exp (-1))*Real.exp (-(j:ℝ))*f j ≤
      ∑ i ∈ range N, h*q^(j*N+i)*f ((j*N+i)/N)
    have pj : q^(j*N)=Real.exp (-(j:ℝ)) := by
      rw [Nat.mul_comm, pow_mul,pn,← Real.exp_nat_mul]; congr 1; ring
    have each (i) (hi : i ∈ range N) :
        h*q^(j*N+i)*f ((j*N+i)/N) = (h*q^i)*(Real.exp (-(j:ℝ))*f j) := by
      have ix : (j*N+i)/N=j := by rw [Nat.mul_comm j N,Nat.mul_add_div hn,Nat.div_eq_of_lt (mem_range.mp hi),Nat.add_zero]
      rw [ix,pow_add,pj]; ring
    rw [sum_congr rfl each,← sum_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right roundMass (mul_nonneg (Real.exp_nonneg _) (hf j))

theorem StageSchedule.score {k m : ℕ} {x δ c B S C E : ℝ} (schedule : StageSchedule k m x δ c B)
    (hk : 2≤(k:ℝ)) (s0 : 0≤S) (c0 : 0≤C) (e0 : 0≤E) (f : ℕ → ℝ)
    (lower : ∀ j : Fin schedule.stages, S*(C-E/(schedule.g j:ℝ)-E/k) ≤ f j.val) :
    S*(C-(C+4*E)/k) ≤ ∑ j ∈ range schedule.stages, stageWeight j*f j := by
  let J := schedule.stages
  have kp : 0<(k:ℝ) := lt_of_lt_of_le (by norm_num) hk
  have tot : (∑ j : Fin J, stageWeight j.val) = 1-Real.exp (-(J:ℝ)) := by
    rw [Fin.sum_univ_eq_sum_range stageWeight J,weight_sum]
  have low : 1-1/(k:ℝ) ≤ ∑ j : Fin J, stageWeight j.val := by rw [tot]; linarith only [schedule.tail]
  have up : (∑ j : Fin J, stageWeight j.val) ≤ 1 := by rw [tot]; linarith only [Real.exp_nonneg (-(J:ℝ))]
  have each := sum_le_sum (s:=univ) (fun (j : Fin J) _ => mul_le_mul_of_nonneg_left (lower j) (weight_nonneg j))
  rw [← Fin.sum_univ_eq_sum_range (fun j => stageWeight j*f j) J]
  apply le_trans _ each
  have eq : (∑ j : Fin J, stageWeight j.val*(S*(C-E/(schedule.g j:ℝ)-E/k))) =
      S*(C*(∑ j : Fin J, stageWeight j.val) - E*(∑ j, stageWeight j.val/(schedule.g j:ℝ))
        - (E/k)*(∑ j : Fin J, stageWeight j.val)) := by
    simp only [mul_sub,mul_sum]
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ s0
  have first := mul_le_mul_of_nonneg_left low c0
  have second := mul_le_mul_of_nonneg_left schedule.loss e0
  have third := mul_le_mul_of_nonneg_left up (div_nonneg e0 kp.le)
  calc
    _ = C*(1-1/k)-E*(3/k)-(E/k)*1 := by ring
    _ ≤ _ := by linarith only [first,second,third]

theorem StageSchedule.matched_score {k m : ℕ} {x δ c B S C E : ℝ} (schedule : StageSchedule k m x δ c B)
    (hk : 2≤(k:ℝ)) (s0 : 0≤S) (c0 : 0≤C) (e0 : 0≤E) (f : ℕ → ℝ) (hf : ∀ j,0≤f j)
    (lower : ∀ j : Fin schedule.stages, S*(C-E/(schedule.g j:ℝ)-E/k) ≤ f j.val) {N : ℕ} (hn : 0<N) :
    S*(C-(3*C+4*E)/k) ≤ (1-2/(k:ℝ)^2)*
      (∑ i ∈ range (schedule.stages*N), (N:ℝ)⁻¹*Real.exp (-(N:ℝ)⁻¹)^i*f (i/N)) := by
  have kp : 0<(k:ℝ) := lt_of_lt_of_le (by norm_num) hk
  have fac : 0≤1-2/(k:ℝ)^2 := by rw [sub_nonneg,div_le_one (sq_pos_of_pos kp)]; nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((schedule.score hk s0 c0 e0 f lower).trans (rounds_score hn f hf schedule.stages)) fac)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ s0
  field_simp
  nlinarith only [mul_nonneg c0 (show 0≤(k:ℝ)^2-k by nlinarith),e0,c0]

end DistinctCycleLengths.RateOrders
