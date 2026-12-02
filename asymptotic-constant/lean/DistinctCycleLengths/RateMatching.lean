module
public import DistinctCycleLengths.RateAccumulation

/-! Finite multistage matching with exponentially weighted overlap.
The witness is a matching in the original edge-indexed system. -/
@[expose] public section
namespace DistinctCycleLengths.RateRound.Process
open Finset
open scoped Classical
noncomputable section
variable {E V J : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
variable (P : Process E V J)

def totalScore (i : ℕ) (score : E → ℝ) :=
  RateHistory.mean P.transition i (fun xs => ∑ e ∈ P.chosen xs, score e)

theorem score_step {D : ℝ} (H : P.Valid D) (i : ℕ) (score : E → ℝ) (hs : ∀ e, 0 ≤ score e) :
    P.totalScore i score+P.h*Real.exp (-P.h*D)*(∑ e, score e*P.expected i (P.stage i) e) ≤
    P.totalScore (i+1) score := by
  let F := P.h*Real.exp (-P.h*D)
  have step (xs : List (Mark E V)) (hx : xs.length=i) :
      (∑ e ∈ P.chosen xs, score e)+F*(∑ e, score e*P.state xs (P.stage i) e) ≤
      ∑ ω, P.transition xs ω * (∑ e ∈ P.chosen (ω::xs), score e) := by
    have pick := P.picked_score H xs score hs
    have stateEq : P.active xs = P.state xs (P.stage i) := by rw [active,hx]
    rw [← stateEq]
    calc
      _ ≤ (∑ e ∈ P.chosen xs, score e)+average P.edge (P.active xs) P.h (fun ω => ∑ e ∈ P.picked xs ω, score e) := by
        apply add_le_add_right; simpa only [mul_comm (score _) _] using pick
      _ = _ := by
        unfold average HadwigerLean.FiniteBernoulli.expect
        simp_rw [chosen,sum_union (P.picked_disjoint H xs _),mul_add]
        rw [sum_add_distrib,← sum_mul,P.transition_sum,one_mul]; apply add_comm
  have m := RateHistory.mono P.transition (P.transition_positive H) i step
  rw [RateHistory.add,RateHistory.scale,RateHistory.sum] at m
  simp_rw [RateHistory.scale] at m
  exact m

theorem multistage_matching {D δ : ℝ} (H : P.Valid D) (C : P.Constants D δ) (δ0 : 0 ≤ δ)
    (T : ℕ) (K ζ : ℝ) (ζ0 : 0 ≤ ζ)
    (growth : Real.exp ((P.h*T)*(2*D^2*P.u)) ≤ K)
    (overlap : ∀ i < T, ∃ c : ℝ, P.h*i ≤ c ∧ P.Overlap (P.stage i) c ζ)
    (score : E → ℝ) (hs : ∀ e, 0 ≤ score e) :
    ∃ M : Finset E, (M : Set E).Pairwise (fun e f => Disjoint (P.edge e) (P.edge f)) ∧
      (∑ i ∈ range T, P.h*Real.exp (-P.h*D)*Real.exp (-P.h)^i*
        (1-(i:ℝ)*(δ+P.η+K*ζ/P.u))*(∑ e, score e*P.initial (P.stage i) e)) ≤ ∑ e ∈ M, score e := by
  let s := δ+P.η+K*ζ/P.u
  let F := P.h*Real.exp (-P.h*D)
  let p := Real.exp (-P.h)
  let gain (i : ℕ) := F*p^i*(1-(i:ℝ)*s)*(∑ e, score e*P.initial (P.stage i) e)
  have fl : 0 ≤ F := mul_nonneg H.positiveStep (Real.exp_nonneg _)
  have gain_step (i : ℕ) (hi : i < T) : P.totalScore i score+gain i ≤ P.totalScore (i+1) score := by
    obtain ⟨c,time,over⟩ := overlap i hi
    have gt : Real.exp ((P.h*i)*(2*D^2*P.u)) ≤ K := by
      apply le_trans _ growth; apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) H.pairTolerance.le)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi.le) H.positiveStep
    apply le_trans _ (P.score_step H i score hs)
    apply add_le_add_right
    have le (e : E) := P.expected_lower H C δ0 i (P.stage i) e c K ζ ζ0 time gt over
    calc
      gain i = F*(∑ e, score e*(p^i*P.initial (P.stage i) e*(1-(i:ℝ)*s))) := by
        unfold gain
        rw [mul_sum,mul_sum]; apply sum_congr rfl; intro e _; ring
      _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ fl; exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (le e) (hs e)
  have total (n : ℕ) (hn : n ≤ T) : (∑ i ∈ range n, gain i) ≤ P.totalScore n score := by
    induction n with
    | zero => simp [totalScore,RateHistory.mean,chosen]
    | succ n ih =>
      rw [sum_range_succ]
      exact (add_le_add_left (ih (by omega)) _).trans (gain_step n (by omega))
  obtain ⟨xs,_len,hxs⟩ := RateHistory.attain P.transition (P.transition_positive H) P.transition_sum T
    (fun xs => ∑ e ∈ P.chosen xs, score e)
  exact ⟨P.chosen xs,P.chosen_matching H xs,(total T le_rfl).trans hxs⟩

end
end DistinctCycleLengths.RateRound.Process
