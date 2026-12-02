module
public import DistinctCycleLengths.Additive
public import DistinctCycleLengths.Cactus
public import DistinctCycleLengths.PaperStatements
public import Mathlib.Analysis.Asymptotics.Defs

/-! Corollary 6.2 with the usual asymptotic notation at positive integer ranks. -/
@[expose] public section
namespace DistinctCycleLengths
open Filter Asymptotics Finset
open scoped Topology

noncomputable def minimumError (r : ℕ) : ℝ :=
  (minimumEdges r : ℝ) - (r : ℝ)^2/sharpCoefficient^2

theorem minimumError_nonneg {r : ℕ} (hr : 0 < r) : 0 ≤ minimumError r := by
  obtain ⟨G,hg,hd,rg⟩ := (show leastOrder r ∈ realizableOrders r from
    Nat.sInf_mem (all_ranks_realizable r))
  have size := rank_eq_of_connected hg
  rw [rg] at size
  have eq : edgeCount G = minimumEdges r := by
    have h : (minimumEdges r : ℝ) + 1 = (leastOrder r : ℝ) + r := by
      exact_mod_cast minimumEdges_add_one (all_ranks_realizable r)
    exact_mod_cast (show (edgeCount G : ℝ) = minimumEdges r by linarith)
  have lo := rank_cost_lower hg hd hr rg
  unfold minimumError
  linarith [show (edgeCount G : ℝ) = minimumEdges r by exact_mod_cast eq]

private theorem bigO_at_positive (f g : ℕ → ℝ) (hg : ∀ n, 0 < n → 1 ≤ g n) :
    (f =O[atTop] g) ↔ ∃ K : ℝ, 0 ≤ K ∧ ∀ n, 0 < n → |f n| ≤ K*g n := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := isBigO_iff.mp h
    obtain ⟨N,hn⟩ := eventually_atTop.mp hc
    let S := ∑ j ∈ range N, |f j|
    have hs : 0 ≤ S := sum_nonneg (fun i _ => abs_nonneg _)
    let K := S + |c|
    have hk : 0 ≤ K := add_nonneg hs (abs_nonneg _)
    refine ⟨K,hk,?_⟩
    intro n hpos
    have hg0 := (zero_le_one.trans (hg n hpos))
    by_cases hnN : n < N
    · have le : |f n| ≤ S := single_le_sum (fun i _ => abs_nonneg (f i)) (mem_range.mpr hnN)
      have hsk : S ≤ K := le_add_of_nonneg_right (abs_nonneg _)
      exact (le.trans hsk).trans (le_mul_of_one_le_right hk (hg n hpos))
    · have bound := hn n (by omega)
      simp only [Real.norm_eq_abs,abs_of_nonneg hg0] at bound
      apply bound.trans (mul_le_mul_of_nonneg_right _ hg0)
      dsimp [K]
      linarith [le_abs_self c]
  · rintro ⟨K,_,h⟩
    apply IsBigO.of_bound K
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (hg n hn))] using h n hn

/-- The equivalence in the second assertion, stated directly using mathlib's Big O. -/
theorem corollary_6_2_bounded_error :
    ((fun n : ℕ => (extremalEdges n : ℝ) - n - sharpCoefficient * Real.sqrt n) =O[atTop]
      (fun _ => (1 : ℝ))) ↔
    (minimumError =O[atTop] (fun r : ℕ => (r : ℝ))) := by
  rw [bigO_at_positive _ _ (fun _ _ => le_rfl),
    bigO_at_positive _ _ (fun n hn => by exact_mod_cast hn)]
  simp only [mul_one]
  change BoundedEdgeError ↔ _
  rw [bounded_edge_error_iff_linear_minimum_error]
  constructor
  · rintro ⟨K,hK,h⟩
    exact ⟨K,hK,fun n hn => (h n hn).2⟩
  · rintro ⟨K,hK,h⟩
    exact ⟨K,hK,fun n hn => ⟨all_ranks_realizable n,h n hn⟩⟩

private theorem scale_bounds {x y : ℝ} (hx : Real.exp 1 < x) (hxy : x ≤ y) :
    0 < Paper.logScale x ∧ Paper.logScale x ≤ Paper.logScale y ∧ Paper.logScale x ≤ Real.log x := by
  have hx0 := (Real.exp_pos _).trans hx
  have hlog : 1 < Real.log x := by simpa using Real.log_lt_log (Real.exp_pos 1) hx
  have hlog0 : 0 < Real.log x := by linarith
  have hll := Real.log_pos hlog
  have hmono := Real.log_le_log hx0 hxy
  have hllmono := Real.log_le_log hlog0 hmono
  refine ⟨Real.sqrt_pos.mpr (mul_pos hlog0 hll),Real.sqrt_le_sqrt
      (mul_le_mul hmono hllmono hll.le (hlog0.le.trans hmono)),?_⟩
  unfold Paper.logScale
  apply (Real.sqrt_le_iff).mpr
  exact ⟨hlog0.le,by nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hlog0) hlog0.le]⟩

/-- The minimum edge count at the first order realizing rank r is n+r, with
n the last smaller order. For r ≥ 8 this n lies between r and r². -/
private theorem preceding_order {r : ℕ} (hr : 8 ≤ r) :
    ∃ n : ℕ, r ≤ n ∧ n ≤ r^2 ∧ minimumEdges r = n+r ∧ maxRank n < r := by
  let N := leastOrder r
  let n := N-1
  have hpos : 0 < N := by
    obtain ⟨G,hg,_,_⟩ := (show N ∈ realizableOrders r from Nat.sInf_mem (all_ranks_realizable r))
    exact Fin.pos_iff_nonempty.mpr hg.nonempty
  have eq : minimumEdges r = n+r := by
    have := minimumEdges_add_one (all_ranks_realizable r)
    change minimumEdges r + 1 = N + r at this
    dsimp [n]; omega
  have hlow := minimumError_nonneg (show 0 < r by omega)
  unfold minimumError at hlow
  rw [eq,Nat.cast_add] at hlow
  have hc := coefficient_pos
  have hh := coefficient_bounds.2
  have low : (r:ℝ)^2 ≤ 4 * ((n:ℝ)+r) := by
    calc
      _ ≤ ((n:ℝ)+r) * sharpCoefficient^2 :=
        (div_le_iff₀ (sq_pos_of_pos hc)).mp (by linarith)
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hh 2) (show 0 ≤ (n:ℝ)+r by positivity)
        linarith
  have hnr : r ≤ n := by
    by_contra! bad
    have r8 : 8 ≤ (r:ℝ) := by exact_mod_cast hr
    have hbad : (n:ℝ)<r := by exact_mod_cast bad
    nlinarith [mul_nonneg (sub_nonneg.mpr r8) (Nat.cast_nonneg (α := ℝ) r)]
  have hup : n ≤ r^2 := by
    have h := minimum_order_le_cactus r
    have form := cactus_order_formula r
    change N ≤ _ at h
    have hmul := Nat.mul_le_mul_right r (show 6 ≤ r by omega)
    have heq : N = n+1 := by dsimp [n]; omega
    nlinarith
  refine ⟨n,hnr,hup,eq,?_⟩
  by_contra! bad
  have lower := (rank_threshold (all_ranks_realizable r) (by omega : 0 < n)).mp bad
  change N ≤ N-1 at lower
  omega

/-- The minimum-cost little-oh estimate in Corollary 6.2 follows from the
prescribed-order estimate in Theorem 1.2. -/
theorem minimum_rate_of_prescribed_order (rate : Paper.prescribedOrderRate) :
    minimumError =o[atTop] (fun r : ℕ => (r:ℝ)^2 / Paper.logScale r) := by
  apply isLittleO_iff.mpr
  intro ε hε
  let δ := ε*sharpCoefficient^2/6
  have hδ : 0 < δ := by dsimp [δ]; positivity [coefficient_pos]
  obtain ⟨n₀,_,hRate⟩ := rate.2 δ hδ
  have hl := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog : Tendsto (fun r : ℕ => Real.log r / r) atTop (𝓝 0) := by simpa [Function.comp_def] using hl
  filter_upwards [eventually_ge_atTop 8,eventually_ge_atTop n₀,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (Real.exp 1),
    hlog.eventually_lt_const (by linarith : 0 < ε/2)] with r hr hn₀ hExp hsmall
  obtain ⟨n,hrn,hn,eq,hm⟩ := preceding_order hr
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hnr : (r:ℝ) ≤ n := by exact_mod_cast hrn
  have hn0 := hr0.trans_le hnr
  obtain ⟨hscale,hscales,hscalelog⟩ := scale_bounds hExp hnr
  have hscalen := hscale.trans_le hscales
  have hS : Real.sqrt n ≤ r := (Real.sqrt_le_iff).mpr ⟨hr0.le,by exact_mod_cast hn⟩
  have hh := hRate n (hn₀.trans hrn)
  have edg : (extremalEdges n : ℝ) - n ≤ r := by
    unfold maxRank at hm
    have : extremalEdges n ≤ n+r := by omega
    exact_mod_cast (show (extremalEdges n : ℤ) - n ≤ r by omega)
  unfold Paper.deficit at hh
  have bound : sharpCoefficient*Real.sqrt n - r ≤ δ*r/Paper.logScale r := by
    calc
      _ ≤ (n : ℝ)+sharpCoefficient*Real.sqrt n-(extremalEdges n : ℝ) := by linarith
      _ ≤ _ := hh
      _ ≤ _ := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hS hδ.le) hscale hscales
  have hs := Real.sq_sqrt hn0.le
  have hsum : sharpCoefficient*Real.sqrt n+r ≤ 3*r := by
    nlinarith [mul_le_mul_of_nonneg_left hS coefficient_pos.le,
      mul_le_mul_of_nonneg_right coefficient_bounds.2 hr0.le]
  have prod := mul_le_mul_of_nonneg_right bound
    (show 0 ≤ sharpCoefficient*Real.sqrt n+r from add_nonneg (mul_nonneg coefficient_pos.le (Real.sqrt_nonneg _)) hr0.le)
  have hi := mul_le_mul_of_nonneg_left hsum
    (div_nonneg (mul_nonneg hδ.le hr0.le) hscale.le)
  have loss : sharpCoefficient^2*(n:ℝ)-(r:ℝ)^2 ≤ (δ*r/Paper.logScale r)*(3*r) := by
    apply le_trans _ (prod.trans hi)
    have heq : sharpCoefficient^2*(Real.sqrt n)^2 = sharpCoefficient^2*n := congrArg _ hs
    nlinarith only [heq]
  have prefixBound : Paper.logScale r ≤ (ε/2)*r :=
    hscalelog.trans ((div_lt_iff₀ hr0).mp hsmall).le
  rw [Real.norm_eq_abs,abs_of_nonneg (minimumError_nonneg (by omega)),Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg _) hscale.le)]
  unfold minimumError; rw [eq,Nat.cast_add]
  have hc := sq_pos_of_pos coefficient_pos
  have num := (le_div_iff₀ hscale).mp (show sharpCoefficient^2*(n:ℝ)-(r:ℝ)^2 ≤
    δ*r*(3*r)/Paper.logScale r by convert loss using 1; ring)
  rw [← mul_div_assoc, le_div_iff₀ hscale]
  apply (mul_le_mul_iff_left₀ hc).mp
  have can : sharpCoefficient^2*((r:ℝ)^2/sharpCoefficient^2)=(r:ℝ)^2 := by field_simp [coefficient_pos.ne']
  have pre := mul_le_mul_of_nonneg_right prefixBound (mul_nonneg hc.le hr0.le)
  dsimp [δ] at num
  linear_combination (norm := ring_nf) num + pre - (Paper.logScale r)*can
  norm_num

end DistinctCycleLengths
