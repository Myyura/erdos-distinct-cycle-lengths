module

public import DistinctCycleLengths.Survival

@[expose] public section

namespace DistinctCycleLengths
open SimpleGraph Finset
open scoped Classical

/-- The geometric series counts each possible positive cycle length at most once. -/
theorem rank_deletion_bound {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (hd : DistinctLengths G) {q : ℝ} (hq : 0 ≤ q) (hlt : q < 1) :
    (rank G : ℝ) ≤ (edgeCount G : ℝ) * (1-q) + 1 / (1-q) - 1 := by
  let lengths := (cycleSets G).image card
  let full := range (edgeCount G + 1)
  have hsub : lengths ⊆ full.erase 0 := by
    intro j hj
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hj
    have hpos := (cycle_nonempty G hc).card_pos
    have hle := card_le_card (mem_powerset.mp (mem_filter.mp hc).1)
    exact mem_erase.mpr ⟨hpos.ne', mem_range.mpr (Nat.lt_succ_of_le hle)⟩
  have hcard : (∑ c ∈ cycleSets G, q ^ c.card) = ∑ j ∈ lengths, q ^ j :=
    (sum_image (f := fun j => q^j) (cycleSets_injective G hd)).symm
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => pow_nonneg hq j)
  have hz : 0 ∈ full := mem_range.mpr (Nat.zero_lt_succ _)
  have add := sum_erase_add full (fun i => q^i) hz
  have all : (∑ j ∈ full, q^j) ≤ 1/(1-q) := by
    apply (le_div_iff₀ (sub_pos.mpr hlt)).mpr
    exact (geom_sum_mul_neg q (edgeCount G + 1)).le.trans (sub_le_self _ (pow_nonneg hq _))
  have raw := rank_expectation hG hq hlt.le
  rw [hcard] at raw
  simp only [pow_zero] at add
  linarith

/-- Optimizing the deletion probability yields the finite-graph bound, before any packing. -/
theorem rank_le_twice_sqrt_sub_one {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (hd : DistinctLengths G) (hm : 0 < edgeCount G) :
    (rank G : ℝ) ≤ 2 * Real.sqrt (edgeCount G) - 1 := by
  let x := Real.sqrt (edgeCount G)
  have hsq : x^2 = edgeCount G := Real.sq_sqrt (Nat.cast_nonneg _)
  have hx : 0 < x := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hx1 : 1 ≤ x := (Real.one_le_sqrt).mpr (by exact_mod_cast hm)
  have hq : 0 ≤ 1 - 1/x := sub_nonneg.mpr ((div_le_one hx).mpr hx1)
  have hlt : 1 - 1/x < 1 := sub_lt_self _ (one_div_pos.mpr hx)
  have raw := rank_deletion_bound hG hd hq hlt
  have heq : ((edgeCount G : ℝ) * (1-(1-1/x)) + 1/(1-(1-1/x)) - 1) = 2*x-1 := by
    rw [← hsq]
    field_simp
    ring
  exact raw.trans_eq heq

theorem seed_le_two {s : ℝ} (hs : s ∈ seedRatios) : s ≤ 2 := by
  obtain ⟨n,G,hG,hd,hm,rfl⟩ := hs
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hm))).mpr
  linarith [rank_le_twice_sqrt_sub_one hG hd hm]

theorem seeds_bddAbove : BddAbove seedRatios := ⟨2, fun _ h => seed_le_two h⟩

end DistinctCycleLengths
