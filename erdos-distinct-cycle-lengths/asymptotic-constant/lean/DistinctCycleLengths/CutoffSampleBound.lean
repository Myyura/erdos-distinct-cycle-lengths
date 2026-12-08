module

public import DistinctCycleLengths.CutoffExpectations
public import DistinctCycleLengths.CutoffMeasurable

/-! Pointwise profit lower bound after averaging the clock histories.
The right-hand side involves only the input total length and its original
cycle lengths, so the metric-family integration uses ordinary finite sums. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset BlockSplit Subdivision
open scoped Classical BigOperators
noncomputable section
variable {m n : ℕ} (G : Edges m n) (k : ℕ) (w : Fin m → ℝ)
def survivingSum (u : ℝ) := ∑ C ∈ cycles G, Real.exp (-u*∑ e ∈ C,w e)
def costProxy (dt : ℝ) (t : ℕ) : ℝ :=
  if t < k then ∑ e,w e else 3/(k:ℝ)*survivingSum G w (t*dt)

private theorem expected_scale {t : ℕ} (p : Fin m → ℝ) (r : ℝ) (f : History m t → ℝ) :
    expected p (fun h => r*f h) = r*expected p f := by simp [expected,mul_sum,mul_left_comm]

theorem clock_budget (hn : 0<n) (hk : 0<k) (wp : ∀ e, 0 ≤ w e) {dt : ℝ} (dp : 0 ≤ dt) (t : ℕ) :
    expected (survival dt w) (fun h => activeCost G k w (piecesAt G k hn t h w)) ≤ costProxy G k w dt t := by
  let P := root G hn w
  obtain ⟨sep,good,_⟩ := root_valid G hn wp
  let p := survival dt w
  have mono {f g : History m t → ℝ} (order : ∀ h, f h ≤ g h) : expected p f ≤ expected p g :=
    expected_mono (fun _ => (Real.exp_pos _).le)
      (fun e => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr dp) (wp e))) order
  unfold costProxy
  split
  · apply le_trans _ (expected_const p t (∑ e,w e)).le
    apply mono
    intro h
    obtain ⟨s,_,_⟩ := state_valid G k w P wp sep good t h
    apply cost_bound
    · intro a ha b hb; exact s _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
    · exact fun _ _ => subset_univ _
    · exact wp
  · let count (h) : ℝ := activeCycles G k (piecesAt G k hn t h w)
    have surv : expected p count ≤ survivingSum G w (t*dt) := by
      simpa only [survivingSum,neg_mul,p,count,piecesAt,P] using expected_active_cycles G k w P sep good wp dp t
    have kp : 0 < (k:ℝ) := by exact_mod_cast hk
    apply le_trans _ (mul_le_mul_of_nonneg_left surv (by positivity : 0 ≤ 3/(k:ℝ)))
    rw [← expected_scale]
    apply mono
    intro h
    have good' := (state_valid G k w P wp sep good t h).2.1
    have low := (active_estimate G k w _ good').1
    change activeCost G k w (state G k w P t h) ≤ 3/(k:ℝ)*(activeCycles G k (state G k w P t h):ℝ)
    field_simp
    linarith

theorem row_sum (hn : 0<n) (dt : ℝ) (t : ℕ) (f : Piece G → ℝ) :
    (∑ b, rowWeight G k hn dt t w b*f b) =
      expected (survival dt w) (fun h => ∑ b ∈ frozen G k (piecesAt G k hn t h w), f b) := by
  unfold rowWeight expected
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  simp_rw [ite_mul,zero_mul]
  rw [← sum_filter]
  simp

theorem sample_bound (hn : 0<n) (hk : 0<k) (wp : ∀ e, 0 ≤ w e) {dt : ℝ} (dp : 0 ≤ dt) (t : ℕ) :
    2*((m+1-n:ℕ):ℝ)-(∑ e,w e) - 2*dt*∑ i ∈ range t, costProxy G k w dt i -
      3/(k:ℝ)*survivingSum G w (t*dt) ≤
    ∑ p, rowWeight G k hn dt t w p * profit G w p := by
  let P := root G hn w
  let p := survival dt w
  obtain ⟨sep,good,initial⟩ := root_valid G hn wp
  let J (i : ℕ) := expected p (fun h => bill G w (state G k w P i h))
  have low (i : ℕ) : 2*((m+1-n:ℕ):ℝ)-(∑ e,w e)-2*dt*∑ j ∈ range i, costProxy G k w dt j ≤ J i := by
    induction i with
    | zero => simpa [J,expected,state,historyMass,bill,P] using initial
    | succ i ih =>
      have step := expected_bill_step G k w P sep good wp dp i
      have budget := clock_budget G k w hn hk wp dp i
      change J i - (2*dt)*_ ≤ J (i+1) at step
      have cmp := mul_le_mul_of_nonneg_left budget (by positivity : 0 ≤ 2*dt)
      rw [sum_range_succ]
      change (2*dt)*expected p (fun h => activeCost G k w (state G k w P i h)) ≤ _ at cmp
      linarith
  let N (h) : ℝ := activeCycles G k (state G k w P t h)
  have surv : expected p N ≤ survivingSum G w (t*dt) := by
    simpa only [survivingSum,neg_mul] using expected_active_cycles G k w P sep good wp dp t
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have keep (h : History m t) : bill G w (state G k w P t h) - 3/k*N h ≤
      ∑ b ∈ frozen G k (state G k w P t h),profit G w b := by
    let Q := state G k w P t h
    have grade := (state_valid G k w P wp sep good t h).2.1
    have act := (active_estimate G k w Q grade).2
    have cheaper : ∑ b ∈ activeSet G k Q, profit G w b ≤ ∑ b ∈ activeSet G k Q, 2*(pieceRank G b:ℝ) :=
      sum_le_sum fun b _ => sub_le_self _ (sum_nonneg fun e _ => wp e)
    have sum := sum_filter_add_sum_filter_not Q (active G k) (profit G w)
    change ∑ b ∈ activeSet G k Q,profit G w b + ∑ b ∈ frozen G k Q,profit G w b = bill G w Q at sum
    change bill G w Q - 3/(k:ℝ)*(activeCycles G k Q:ℝ) ≤ _
    field_simp
    nlinarith [mul_nonneg kp.le (sub_nonneg.mpr cheaper)]
  have bound := expected_mono (p := p) (fun _ => (Real.exp_pos _).le)
    (fun e => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr dp) (wp e))) keep
  rw [expected_linear] at bound
  rw [row_sum]
  have cmp := mul_le_mul_of_nonneg_left surv (by positivity : 0 ≤ 3/(k:ℝ))
  change J t - 3/(k:ℝ)*expected p N ≤ _ at bound
  exact le_trans (by linarith [low t]) bound

end
end DistinctCycleLengths.Mesh.Cutoff
