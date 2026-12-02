module

public import DistinctCycleLengths.SeedBound
public import Mathlib.Order.Filter.AtTopBot.Archimedean

@[expose] public section

namespace DistinctCycleLengths
open SimpleGraph Filter
open scoped Classical Topology

theorem zero_mem_seedRatios : (0 : ℝ) ∈ seedRatios := by
  obtain ⟨T, _, ht⟩ := (connected_top (V := Fin 2)).exists_isTree_le
  have h : edgeCount T + 1 = 2 := by simpa [edgeCount] using ht.card_edgeFinset
  have he : edgeCount T = 1 := by omega
  exact ⟨2,T,ht.connected,distinctLengths_of_acyclic ht.isAcyclic,by omega,by simp [rank,he]⟩

theorem coefficient_bounds : 0 ≤ sharpCoefficient ∧ sharpCoefficient ≤ 2 :=
  ⟨le_csSup seeds_bddAbove zero_mem_seedRatios, csSup_le ⟨0,zero_mem_seedRatios⟩
    (fun _ hs => seed_le_two hs)⟩

theorem rank_eq_of_connected {n : ℕ} {G : SimpleGraph (Fin n)} (hg : G.Connected) :
    (rank G : ℝ) = (edgeCount G : ℝ) + 1 - n := by
  have bound : n ≤ edgeCount G + 1 := by
    simpa [edgeCount, Nat.card_eq_fintype_card, edgeFinset_card] using hg.card_vert_le_card_edgeSet_add_one
  simp [rank,Nat.cast_sub bound]

theorem rank_le_coefficient {n : ℕ} {G : SimpleGraph (Fin n)} (hg : G.Connected)
    (hd : DistinctLengths G) (hm : 0 < edgeCount G) :
    (rank G : ℝ) ≤ sharpCoefficient * Real.sqrt (edgeCount G) := by
  have h := le_csSup seeds_bddAbove (show (rank G : ℝ) / Real.sqrt (edgeCount G) ∈ seedRatios from
    ⟨n,G,hg,hd,hm,rfl⟩)
  exact (div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hm))).mp h

/-- A pointwise bound sufficient for the upper limit in Theorem 1.1. -/
theorem surplus_upper {n : ℕ} (hn : 2 ≤ n) :
    surplus n ≤ sharpCoefficient + sharpCoefficient^2 / Real.sqrt n := by
  have hn' : 0 < n := by omega
  let := Fin.pos_iff_nonempty.mp hn'
  obtain ⟨G,hd,he⟩ := extremal_attained n
  have hg := extremal_connected hd he
  have hr := rank_eq_of_connected hg
  have hm : 0 < edgeCount G := by
    have b := Nat.zero_le (rank G)
    by_contra! neg
    have hzero : edgeCount G = 0 := by omega
    have nn : (2:ℝ) ≤ n := by exact_mod_cast hn
    simp [hzero] at hr
    linarith only [hr,nn,Nat.cast_nonneg (α := ℝ) (rank G)]
  have h := rank_le_coefficient hg hd hm
  let x := Real.sqrt n
  let y := Real.sqrt (edgeCount G)
  have hx : 0 < x := Real.sqrt_pos.mpr (by exact_mod_cast hn')
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hx2 : x^2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hy2 : y^2 = edgeCount G := Real.sq_sqrt (Nat.cast_nonneg _)
  change _ ≤ sharpCoefficient * y at h
  have hc := coefficient_bounds.1
  have hyx : y ≤ x + sharpCoefficient := by
    by_contra! gt
    have hprod := mul_pos (sub_pos.mpr gt) (show 0 < y + x by linarith)
    nlinarith [mul_nonneg hc hx.le]
  unfold surplus
  rw [← he]
  change _ / x ≤ sharpCoefficient + sharpCoefficient^2/x
  apply (div_le_iff₀ hx).mpr
  rw [add_mul, div_mul_cancel₀ _ hx.ne']
  nlinarith [mul_le_mul_of_nonneg_left hyx hc]

theorem eventually_surplus_lt {a : ℝ} (ha : sharpCoefficient < a) :
    ∀ᶠ n in atTop, surplus n < a := by
  have x : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have small : Tendsto (fun n : ℕ => sharpCoefficient^2 / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop x
  filter_upwards [eventually_ge_atTop 2, small.eventually_lt_const (sub_pos.mpr ha)] with n hn he
  linarith [surplus_upper hn]

/-- Single-seed consequence needed from the subdivision packing lemma. -/
def SeedPropagation : Prop :=
  ∀ s ∈ seedRatios, ∀ a < s, ∀ᶠ n in atTop, a < surplus n

theorem limit_of_propagation (h : SeedPropagation) :
    Tendsto surplus atTop (𝓝 sharpCoefficient) := by
  refine tendsto_order.mpr ⟨?_, fun _ => eventually_surplus_lt⟩
  intro a ha
  obtain ⟨s,hs,has⟩ := exists_lt_of_lt_csSup ⟨0,zero_mem_seedRatios⟩ ha
  exact h s hs a has

/-- The all-orders strict inequality in Section 4 from the augmented graph's
packing estimate. The extra cycle lengths one and two are reserved for the
loop and the parallel pair. -/
theorem strict_of_augmented_bound {n : ℕ} (hn : 1 ≤ n)
    (haug : ((extremalEdges n : ℝ) - n + 3)^2 ≤ sharpCoefficient^2 * (extremalEdges n + 3 : ℝ)) :
    (extremalEdges n : ℝ) < n + sharpCoefficient * Real.sqrt n := by
  obtain ⟨hc,hc2⟩ := coefficient_bounds
  let y : ℝ := (extremalEdges n : ℝ) - n
  let x := Real.sqrt n
  have hx : 1 ≤ x := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hx2 : x^2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  by_contra! bad
  have hy : sharpCoefficient * x ≤ y := by dsimp [y,x]; linarith
  have hyc : sharpCoefficient ≤ y := by nlinarith [mul_nonneg hc (sub_nonneg.mpr hx)]
  have hc4 : sharpCoefficient^2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc2) (show 0 ≤ 2+sharpCoefficient by linarith)]
  have hyy := mul_self_le_mul_self (mul_nonneg hc (by linarith : 0 ≤ x)) hy
  have hsq : (sharpCoefficient*x)*(sharpCoefficient*x) = sharpCoefficient^2 * n := by rw [← hx2]; ring
  rw [hsq] at hyy
  have hh : (y+3)^2 ≤ sharpCoefficient^2 * ((n:ℝ) + y + 3) := by
    dsimp [y]; convert haug using 2; ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hc4) (show 0 ≤ y by linarith),
    mul_nonneg (sub_nonneg.mpr hc2) hc]

end DistinctCycleLengths
