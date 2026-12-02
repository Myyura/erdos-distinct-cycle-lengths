module

public import DistinctCycleLengths.CutoffStages
public import DistinctCycleLengths.CutoffSampleBound

/-! The exact two contributions charged in a dyadic interval: recursive
rank cuts and subsequent edge failures. Both use the original cycle Laplace
sum even when the set of active blocks depends on the full earlier history. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset
open scoped Classical BigOperators
noncomputable section
variable {m n : ℕ} (G : Edges m n) {c : ℝ} (rule : BalancedRule G c) (k : ℕ)
    (T dt : ℕ → ℝ) (hn : 0<n) (w : Fin m → ℝ)

theorem clock_after (wp : ∀ e, 0 ≤ w e) {d : ℝ} (dp : 0 ≤ d)
    (P : Finset (Piece G)) (sep : Separate G P) (good : ∀ p ∈ P, 0 ≤ profit G w p) :
    bill G w P - (2*d)*activeCost G k w P ≤
      ∑ x,clockMass (survival d w) x * bill G w (step G k w P x) := by
  let prob := clockMass (survival d w)
  have nn (x) : 0 ≤ prob x := clock_nonneg (fun _ => (Real.exp_pos _).le)
    (fun e => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr dp) (wp e))) x
  have mix := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left (step_spec G k w wp sep good x).2.2 (nn x))
  let failedCost (x) := ∑ p ∈ P,(failed G k p x:ℝ)
  have expand : (∑ x, prob x*(bill G w P-2*failedCost x)) =
      bill G w P - 2*∑ x,prob x*failedCost x := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,prob,clock_total,one_mul,mul_left_comm _ (2:ℝ),mul_sum]
  change (∑ x,prob x*(bill G w P-2*failedCost x)) ≤ _ at mix
  rw [expand] at mix
  have loss := one_step_drops G k w P d
  change (∑ x,prob x*failedCost x) ≤ d*activeCost G k w P at loss
  apply le_trans _ mix
  linarith only [loss]

def gross (i : ℕ) := expectAt dt w (fun h => bill G w (stageState G rule k T hn w i h))

def stageCharge (i : ℕ) : ℝ :=
  if i=0 then 2*dt i * ∑ e,w e
  else (4*c/(T i)^2 + 4*(dt i)*(T i)/(k:ℝ)^2)*survivingSum G w (∑ j ∈ range i,dt j)

theorem gross_step (cn : 0 ≤ c) (hk : 2 ≤ k) (tp : ∀ i, 0 < T i) (dp : ∀ i, 0 ≤ dt i)
    (wp : ∀ e, 0 ≤ w e) (i : ℕ) :
    gross G rule k T dt hn w i-stageCharge (c:=c) G k T dt w i ≤ gross G rule k T dt hn w (i+1) := by
  have ti := tp i
  have di := dp i
  have d0 := dp 0
  let P (h : History m i) := stageState G rule k T hn w i h
  let A (h : History m i) := prepare G rule k T w i (P h)
  have pv (h) : valid G k w h (P h) := valid_stage G rule k T hn w cn hk tp wp i h
  have av (h) : valid G k w h (A h) := valid_prepare G rule k T w cn hk tp wp (pv h)
  have mono := expectAt_mono dt w dp wp (fun h => clock_after G k w wp (dp i) (A h) (av h).1 (av h).2.1)
  rw [expectAt_linear] at mono
  change _ ≤ expectAt dt w (fun h : History m i => ∑ x,clockMass (survival (dt i) w) x * bill G w
    (stageState G rule k T hn w (i+1) (Fin.cons x h))) at mono
  rw [← expectAt_step dt w i (fun h => bill G w (stageState G rule k T hn w (i+1) h))] at mono
  apply le_trans _ mono
  let N := survivingSum G w (∑ j ∈ range i,dt j)
  have countP : expectAt dt w (fun h => (activeCycles G k (P h):ℝ)) ≤ N := active_of_valid G k w P pv dt dp wp
  have countA : expectAt dt w (fun h => (activeCycles G k (A h):ℝ)) ≤ N := active_of_valid G k w A av dt dp wp
  have scale (a : ℝ) (f : History m i → ℝ) : expectAt dt w (fun h => a*f h) = a*expectAt dt w f :=
    by simp [expectAt,mul_sum,mul_left_comm]
  by_cases early : i=0
  · have before (h) : A h=P h := by simp [A,prepare,early]
    have cheap (h) : activeCost G k w (A h) ≤ ∑ e,w e := by
      apply cost_bound G (activeSet G k (A h)) _ univ (fun _ _ => subset_univ _) w wp
      exact fun a ha b hb => (av h).1 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
    have bound := expectAt_mono dt w dp wp cheap
    rw [expectAt_const] at bound
    simp only [stageCharge,early,ite_true]
    subst i
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 2*dt 0)) _
  · have ready (h) : A h = intervalStart G rule k (T i) w (P h) := by simp [A,prepare,early]
    have current (h) := intervalStart_spec G rule k (T i) w cn hk (tp i) wp (P h) (pv h).1 (pv h).2.1
    have cut := expectAt_mono dt w dp wp (fun h => (current h).2.2)
    simp_rw [← ready] at cut
    rw [expectAt_linear] at cut
    have activity (h) : activeCost G k w (A h) ≤ 2*(T i)/(k:ℝ)^2*(activeCycles G k (A h):ℝ) := by
      apply interval_cost G k (T i) w (by omega) (tp i) (A h) (av h).2.1
      intro p hp act
      rw [ready] at hp
      exact ((current h).2.1 p hp).2 act |>.1
    have activeMix := expectAt_mono dt w dp wp activity
    rw [scale] at activeMix
    have paid := mul_le_mul_of_nonneg_left countP (by positivity : 0 ≤ 4*c/(T i)^2)
    have qty := activeMix.trans (mul_le_mul_of_nonneg_left countA (by positivity : 0 ≤ 2*(T i)/(k:ℝ)^2))
    have charge := mul_le_mul_of_nonneg_left qty (by positivity : 0 ≤ 2*dt i)
    change gross G rule k T dt hn w i - (4*c/(T i)^2)*(expectAt dt w fun h => (activeCycles G k (P h):ℝ)) ≤ _ at cut
    simp only [stageCharge,early,ite_false]
    change gross G rule k T dt hn w i - _*N ≤ _
    simp only [div_eq_mul_inv] at paid cut charge ⊢
    linarith only [paid,cut,charge]

end
end DistinctCycleLengths.Mesh.Cutoff
