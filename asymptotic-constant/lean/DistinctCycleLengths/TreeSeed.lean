module

public import DistinctCycleLengths.TreeIntegral
public import DistinctCycleLengths.Limit

/-! # From the tree price on graphs to the sharp coefficient

For the decreasing tree price, uniform edge lengths suffice. Distinct integer
cycle lengths put the right-endpoint rectangles into disjoint mesh intervals. -/

public section

namespace DistinctCycleLengths.TreeBound

open SimpleGraph Finset MeasureTheory Set
open scoped Classical

/-- Right-endpoint sums for a finite mesh lie below the full price integral. -/
theorem meshPriceSum {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    a * (∑ i ∈ range n, treePrice ((i+1 : ℕ) * a)) ≤ treeIntegralConstant := by
  have hint := treePrice_integrable_and_integral.1
  let x := fun i : ℕ => (i : ℝ)*a
  have hx0 (i : ℕ) : 0 ≤ x i := mul_nonneg (Nat.cast_nonneg _) ha
  have hstep (i : ℕ) : x (i+1) = x i + a := by dsimp [x]; push_cast; ring
  have hlocal {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
      IntervalIntegrable treePrice volume p q :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).mpr
      (hint.mono_set (fun _ h => hp.trans_lt h.1))
  have finiteBound (k : ℕ) : a * (∑ i ∈ range k, treePrice (x (i+1))) ≤
      ∫ t in (0:ℝ)..x k, treePrice t := by
    induction k with
    | zero => simp [x]
    | succ k ih =>
      have hle : x k ≤ x (k+1) := by rw [hstep]; linarith
      have hfi := hlocal (hx0 k) hle
      have h := intervalIntegral.integral_mono_on (g := treePrice)
        (f := fun _ : ℝ => treePrice (x (k+1))) hle intervalIntegrable_const hfi
        (fun _ hz => treePrice_antitone hz.2)
      rw [intervalIntegral.integral_const, smul_eq_mul, hstep, add_sub_cancel_left] at h
      rw [sum_range_succ, mul_add, ← intervalIntegral.integral_add_adjacent_intervals
        (hlocal le_rfl (hx0 k)) hfi]
      rw [← hstep] at h
      exact add_le_add ih h
  have ht := intervalIntegral.integral_interval_add_Ioi hint
    (hint.mono_set (Ioi_subset_Ioi (hx0 n)))
  have hn := setIntegral_nonneg (μ := volume) (measurableSet_Ioi (a := x n))
    (fun t _ => treePrice_nonneg t)
  change a * (∑ i ∈ range n, treePrice (x (i+1))) ≤ _
  rw [← treePrice_integral]; linarith [finiteBound n]

/-- Remaining graph-theoretic obligation restricted to uniformly weighted
connected simple graphs, with actual cycles as distinct edge sets. -/
@[expose] def UniformTreePrice : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), G.Connected → DistinctLengths G →
    ∀ a : ℝ, 0 < a →
      2*(rank G : ℝ)-(edgeCount G : ℝ)*a ≤ ∑ c ∈ cycleSets G, treePrice (c.card * a)

theorem sharpCoefficient_le_of_uniformTreePrice (hprice : UniformTreePrice) :
    sharpCoefficient ≤ Real.sqrt treeIntegralConstant := by
  have hI : 0 ≤ treeIntegralConstant := by
    rw [← treePrice_integral]
    exact setIntegral_nonneg measurableSet_Ioi (fun t _ => treePrice_nonneg t)
  apply csSup_le ⟨0, zero_mem_seedRatios⟩
  rintro s ⟨n, G, hG, hd, hm, rfl⟩
  let m : ℝ := edgeCount G
  let r : ℝ := rank G
  have hmpos : 0 < m := by dsimp [m]; exact_mod_cast hm
  have hr : 0 ≤ r := Nat.cast_nonneg _
  change r / Real.sqrt m ≤ _
  rcases hr.eq_or_lt with hzero | hpos
  · rw [← hzero, zero_div]; exact Real.sqrt_nonneg _
  let a := r/m
  have ha : 0 < a := div_pos hpos hmpos
  let j := fun c : Finset (Edge n) => c.card - 1
  have hj (c) (hc : c ∈ cycleSets G) : j c + 1 = c.card := by
    have hcpos := (cycle_nonempty G hc).card_pos
    dsimp [j]; omega
  have hinj : Set.InjOn j (cycleSets G : Set (Finset (Edge n))) := by
    intro c hc d hd' he
    apply cycleSets_injective G hd hc hd'
    rw [← hj c hc, ← hj d hd', he]
  have hsub : (cycleSets G).image j ⊆ range (edgeCount G) := by
    intro i hi
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
    have hle := Finset.card_le_card (mem_powerset.mp (mem_filter.mp hc).1)
    change c.card ≤ edgeCount G at hle
    have he := hj c hc
    apply Finset.mem_range.mpr; omega
  let w := fun i : ℕ => treePrice ((i+1 : ℕ)*a)
  have hcycle : (∑ c ∈ cycleSets G, treePrice (c.card * a)) ≤
      ∑ i ∈ range (edgeCount G), w i := by
    calc
      _ = ∑ c ∈ cycleSets G, w (j c) := by
        apply sum_congr rfl; intro c hc; simp only [w, hj c hc]
      _ = ∑ i ∈ (cycleSets G).image j, w i := (sum_image hinj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => treePrice_nonneg _)
  have hpay : 2*r-m*a ≤ ∑ i ∈ range (edgeCount G), w i := (hprice G hG hd a ha).trans hcycle
  have hraw := (mul_le_mul_of_nonneg_left hpay ha.le).trans (meshPriceSum ha.le (edgeCount G))
  have halg : a*(2*r-m*a) = r^2/m := by dsimp [a]; field_simp; ring
  rw [halg] at hraw
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hmpos)).mpr
  apply (sq_le_sq₀ hr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hI, Real.sq_sqrt hmpos.le]
  exact (div_le_iff₀ hmpos).mp hraw

end DistinctCycleLengths.TreeBound
