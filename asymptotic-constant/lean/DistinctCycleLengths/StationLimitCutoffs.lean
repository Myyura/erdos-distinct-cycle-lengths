module
public import DistinctCycleLengths.StationLimitProfile

/-! Positive fractions of the path-count and cycle-count thresholds tend to
infinity only after the source subsequence has been chosen. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations.ThresholdProfile
open Filter Finset
open scoped Topology Classical

/-- A nonnegative decreasing summable sequence is o(1/k), also when
evaluated at the integer part of a positive multiple of k. -/
theorem scaled_survival {f : ℕ → ℝ} (nonneg : ∀ p, 0 ≤ f p) (decr : Antitone f)
    (summ : Summable f) {ε η : ℝ} (ep : 0 < ε) (ηp : 0 < η) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ)*f ⌊ε*k⌋₊ < η := by
  obtain ⟨H,headMass⟩ := (summ.hasSum.tendsto_sum_nat.eventually_const_lt
    (show (∑' j,f j)-ε*η/2 < ∑' j,f j by nlinarith only [mul_pos ep ηp])).exists
  have grow : Tendsto (fun k : ℕ => ε*(k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ep
  have order : Tendsto (fun k : ℕ => ⌊ε*(k:ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp grow
  filter_upwards [order.eventually_ge_atTop (2*H)] with k hk
  let p := ⌊ε*(k:ℝ)⌋₊
  have hh : H ≤ p+1 := by change 2*H ≤ p at hk; omega
  have lower : ((p+1-H:ℕ):ℝ)*f p ≤ ∑ j ∈ Ico H (p+1), f j := by
    simpa only [sum_const,nsmul_eq_mul,Nat.card_Ico] using
      (sum_le_sum (s := Ico H (p+1)) (fun j hj => decr (Nat.le_of_lt_succ (mem_Ico.mp hj).2)))
  have upper := summ.sum_le_tsum (range (p+1)) (fun j _ => nonneg j)
  have split := sum_range_add_sum_Ico f hh
  have coef : ε*k ≤ 2*((p+1-H:ℕ):ℝ) := by
    have floor : ε*k < (p:ℝ)+1 := Nat.lt_floor_add_one _
    have hb : 2*(H:ℝ) ≤ (p:ℝ) := by exact_mod_cast hk
    rw [Nat.cast_sub hh,Nat.cast_add_one]
    linarith
  have mult := mul_le_mul_of_nonneg_right coef (nonneg p)
  apply (mul_lt_mul_iff_right₀ ep).mp
  nlinarith only [headMass,split,upper,lower,mult]

theorem fixed_rank_limit {s : ℕ → ThresholdProfile} {l : ThresholdProfile} {M : ℝ}
    (bd : l.Bounded M) (conv : Converges s l)
    (tight : ∀ V, ∀ η : ℝ, 0 < η → ∀ᶠ h : ℕ in atTop, ∀ᶠ n : ℕ in atTop, (s n).rank V h ≤ η) :
    ∀ V, Tendsto (l.rank V) atTop (𝓝 0) := by
  intro V
  apply Metric.tendsto_nhds.mpr
  intro η ηp
  filter_upwards [tight V (η/2) (by linarith)] with h ht
  have upper := le_of_tendsto (conv.rank V h) ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (bd.rank_range V h).1]
  linarith

/-- The same source subsequence works for all positive epsilon, delta and all
desired errors. The cutoff in the station count may depend on these and k. -/
theorem cutoffs {s : ℕ → ThresholdProfile} {M A : ℝ} (bd : ∀ n, (s n).Bounded M)
    (moment : ∀ n h V, 2 ≤ h → h ≤ V → ∑ p ∈ range h, (s n).high V p ≤ A)
    (tight : ∀ V, ∀ η : ℝ, 0 < η → ∀ᶠ h : ℕ in atTop, ∀ᶠ n : ℕ in atTop, (s n).rank V h ≤ η) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε δ η : ℝ, 0 < ε → 0 < δ → 0 < η →
      ∀ᶠ k : ℕ in atTop, ∃ V : ℕ, k ≤ V ∧ ∀ᶠ n : ℕ in atTop,
        (∑ p ∈ range k,(s (φ n)).high V p) ≤ A ∧
        (k:ℝ)*(s (φ n)).high V ⌊ε*k⌋₊ < η ∧ (s (φ n)).rank V ⌊δ*(k:ℝ)^2⌋₊ < η := by
  obtain ⟨φ,mφ,l,bl,conv⟩ := extract bd
  have ⟨summ,_,anti⟩ := infinite_first_moment conv bl (fun n => moment (φ n))
  have nonneg (p) : 0 ≤ l.infiniteStation p := ge_of_tendsto' (high_at_infinity bl p)
    (fun V => (bl.high_range V p).1)
  have rt := fixed_rank_limit bl conv (fun V η hη => (tight V η hη).mono
    (fun _ hw => mφ.tendsto_atTop.eventually hw))
  refine ⟨φ,mφ,?_⟩
  intro ε δ η ep dp hp
  have qm : Tendsto (fun k : ℕ => ⌊δ*(k:ℝ)^2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop dp)
  filter_upwards [scaled_survival nonneg anti summ ep hp,
    qm.eventually (uniform_finite_rank bl rt hp),eventually_ge_atTop 2] with k high rank hk
  have waitV := ((high_at_infinity bl ⌊ε*k⌋₊).const_mul (k:ℝ)).eventually_lt_const high
  obtain ⟨V,cut,large⟩ := (waitV.and (eventually_ge_atTop k)).exists
  refine ⟨V,large,?_⟩
  filter_upwards [((conv.high V ⌊ε*k⌋₊).const_mul (k:ℝ)).eventually_lt_const cut,
    (conv.rank V ⌊δ*(k:ℝ)^2⌋₊).eventually_lt_const (rank V)] with n pathLim rankLim
  exact ⟨moment (φ n) k V hk large,pathLim,rankLim⟩

end DistinctCycleLengths.Stations.ThresholdProfile
