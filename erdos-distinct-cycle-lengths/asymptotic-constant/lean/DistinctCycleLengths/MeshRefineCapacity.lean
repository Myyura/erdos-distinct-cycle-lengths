module

public import DistinctCycleLengths.MeshMarginal
public import DistinctCycleLengths.MeshTransport

/-! A capacity estimate for a finite collection of original cycles, each
receiving twice as many independent geometric coordinates as its edge count. -/

public section

namespace DistinctCycleLengths.Mesh

open Finset
open scoped BigOperators

variable {C : Type*} [Fintype C]

/-- Apply the odd Pascal sum to the actual cycle occurrences, with arbitrary
nonnegative row weights. For a `j`-edge cycle the number of geometric
coordinates is `2*j`. The estimate covers all output slots of length ≥ 2. -/
theorem refined_cycle_capacity (edges : C → ℕ) (w : C → ℝ)
    (pos : ∀ c, 0 < edges c)
    (cap : ∀ j, (∑ c : C with edges c = j, w c) ≤ 1) (n : ℕ) :
    (4 / (2 : ℝ) ^ (n+2)) *
      (∑ c : C, w c * ((n+1).choose (2 * edges c - 1) : ℝ)) ≤ 1 := by
  classical
  let col (c : C) := 2 * edges c - 1
  let load (j : ℕ) := ∑ c : C with col c = j, w c
  have same (j : ℕ) (hj : Odd j) : ∀ c, col c = j ↔ edges c = j/2+1 := by
    obtain ⟨j', hj'⟩ := hj
    intro c
    dsimp [col]
    have := pos c
    omega
  have nonodd (j : ℕ) (hj : ¬ Odd j) (c : C) : col c ≠ j := by
    intro h
    apply hj
    refine ⟨edges c - 1, ?_⟩
    dsimp [col] at h
    have := pos c
    omega
  have vacant (j : ℕ) (hj : ¬ Odd j) : load j = 0 := by simp [load, nonodd j hj]
  have hcap (j : ℕ) : load j ≤ 1 := by
    by_cases hj : Odd j
    · simpa [load, same j hj] using cap (j/2+1)
    · rw [vacant j hj]; norm_num
  have hslot := fourfold_slot_capacity n load hcap
  apply le_trans _ hslot
  apply le_of_eq
  congr 1
  let coeff (j : ℕ) : ℝ := (n+1).choose j
  change ∑ c, w c * coeff (col c) =
    ∑ j ∈ range (n+2), if Odd j then load j * coeff j else 0
  symm
  calc
    _ = ∑ j ∈ range (n+2), load j * coeff j := sum_congr rfl (fun j _ => by
      by_cases h : Odd j <;> simp [h, vacant])
    _ = ∑ j ∈ range (n+2), ∑ c : C with col c = j, w c * coeff (col c) := by
      refine sum_congr rfl fun j _ => ?_
      dsimp [load]; rw [sum_mul]
      exact sum_congr rfl fun c hc => by rw [(mem_filter.mp hc).2]
    _ = ∑ c : C with col c ∈ range (n+2), w c * coeff (col c) :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    _ = ∑ c, w c * coeff (col c) := by
      apply sum_subset (filter_subset ..)
      intro c hc hfilter
      have h : n + 1 < col c := by
        simp only [mem_filter, mem_univ, true_and, mem_range] at hfilter
        omega
      simp [coeff, Nat.choose_eq_zero_of_lt h]

/-- Finite-sample slot bound. Occurrences on the same input graph can share
arbitrarily many geometric coordinates; linearity only uses each cycle's
own marginal. -/
theorem sampled_cycle_capacity (I : C → Type*) [∀ c, Fintype (I c)]
    [∀ c, DecidableEq (I c)] (S : (c : C) → Finset (I c)) (edges : C → ℕ)
    (sizes : ∀ c, (S c).card = 2 * edges c) (w : C → ℝ) (hw : ∀ c, 0 ≤ w c)
    (pos : ∀ c, 0 < edges c) (cap : ∀ j, (∑ c : C with edges c = j, w c) ≤ 1)
    {B n : ℕ} (ht : n+2 ≤ B) :
    4 * (∑ c : C, w c * (∑ x : I c → Fin (B+1),
      if ∑ i : ↥(S c), duration (x i) = n+2 then jointMass x else 0)) ≤ 1 := by
  have per (c : C) : (S c).Nonempty := by
    apply card_pos.mp
    rw [sizes]; exact Nat.mul_pos (by decide) (pos c)
  have h := sum_le_sum (s := (univ : Finset C)) (fun c _ =>
    mul_le_mul_of_nonneg_left (geometric_subset_mass (S c) (per c) ht) (hw c))
  simp only [sizes] at h
  calc
    _ ≤ 4 * ∑ c : C, w c *
        (((n+1).choose (2*edges c-1) : ℝ) * (1/2 : ℝ)^(n+2)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [show n+2-1 = n+1 by omega] using h
    _ = (4 / (2 : ℝ)^(n+2)) * ∑ c : C, w c * ((n+1).choose (2*edges c-1) : ℝ) := by
      simp_rw [← mul_assoc, ← sum_mul]
      rw [one_div, inv_pow]
      ring
    _ ≤ 1 := refined_cycle_capacity edges w pos cap n

end DistinctCycleLengths.Mesh
