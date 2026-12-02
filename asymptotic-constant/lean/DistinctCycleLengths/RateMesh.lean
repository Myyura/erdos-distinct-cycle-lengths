module
public import DistinctCycleLengths.RateTest
public import DistinctCycleLengths.MeshCountableRounding

/-! Rounding families for the prescribed-order matching test. Every positive
output column passes the same low-rank cycle test as its source. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Poisson
open Finset MeasureTheory MetricFamily EarCount
open scoped Classical

private theorem remove_negative {k : ℕ} (hk : 0 < k) (P : MeshBlock k → Prop) (y : MeshBlock k → ℝ)
    (hy : y ∈ feasible multiplicity) (support : ∀ b, 0 < y b → P b) :
    ∃ z ∈ feasible multiplicity, (∀ b, 0 < z b → P b ∧ blockEdges b ≤ 2*k*blockRank b) ∧
      objective blockRank blockEdges k y ≤ objective blockRank blockEdges k z := by
  let keep (b : MeshBlock k) := blockEdges b ≤ 2*k*blockRank b
  let z (b : MeshBlock k) := if keep b then y b else 0
  have le (b) : z b ≤ y b := by by_cases h : keep b <;> simp [z,h,hy.1 b]
  refine ⟨z,⟨fun b => by by_cases hb : keep b <;> simp [z,hb,hy.1 b],fun j =>
    (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (le b) (Nat.cast_nonneg _)).trans (hy.2 j)⟩,?_,?_⟩
  · intro b h
    refine ⟨support b (h.trans_le (le b)),?_⟩
    by_contra fail
    have deny : ¬keep b := fail
    simp [z,deny] at h
  · apply sum_le_sum; intro b _
    by_cases hb : keep b
    · simp [z,hb]
    · have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
      have bad : ((2*k*blockRank b : ℕ) : ℝ) < (blockEdges b:ℝ) := by exact_mod_cast Nat.lt_of_not_ge hb
      have neg : 2*(blockRank b:ℝ)/k - (blockEdges b:ℝ)/(k:ℝ)^2 ≤ 0 := by
        push_cast at bad
        field_simp
        nlinarith
      simp [z,hb,mul_nonpos_of_nonpos_of_nonneg neg (hy.1 b)]

theorem rounding_rateTest {ι : Type*} [Fintype ι] (F : MetricFamily ι) {k : ℕ} (hk : 0<k)
    (h : F.Admissible) (cap : F.cycleMeasure ≤ volume) (bound : ∀ i, (cycles (F.graph i)).card ≤ k^2)
    {s c t : ℝ} (test : ∀ i, RateTest (F.graph i) s c t) :
    ∃ y ∈ feasible (@multiplicity k),
      (∀ b, 0< y b → RateTest b.val.2.2 s c t ∧ blockEdges b ≤ 2*k*blockRank b) ∧
      2*F.integratedRank-F.integratedCost-2/(k:ℝ) ≤ objective blockRank blockEdges k y := by
  have positive i : 0 < F.vertices i := by
    have conn := (h i).2.1
    rw [connectedOn,decide_eq_true_eq] at conn
    obtain ⟨v,_⟩ := conn.1
    exact Nat.zero_lt_of_lt v.isLt
  obtain ⟨z,hz,keep,profit⟩ := rounding_feasible_supported F hk h cap
    (fun b => RateTest b.val.2.2 s c t) (fun i a =>
      rate_sample_rows (F.graph i) (fun e => (a e).val) (test i) hk (positive i) (bound i))
  obtain ⟨y,hy,use,upper⟩ := remove_negative hk _ z hz keep
  exact ⟨y,hy,use,profit.trans upper⟩

/-- The restricted optimizer permits exhaustion by finite sets of input graph
types without introducing columns from graphs that fail the matching test. -/
theorem rounding_rateTest_of_hasSum {ι : Type*} (F : MetricFamily ι) {k : ℕ} (hk : 0<k)
    (h : F.Admissible) (cap : Measure.sum (typeCycles F) ≤ volume)
    (bound : ∀ i, (cycles (F.graph i)).card ≤ k^2) {s c t R M : ℝ}
    (test : ∀ i, RateTest (F.graph i) s c t)
    (r : HasSum (typeRank F) R) (cost : HasSum (typeCost F) M) :
    ∃ y ∈ feasible (@multiplicity k),
      (∀ b, 0< y b → RateTest b.val.2.2 s c t ∧ blockEdges b ≤ 2*k*blockRank b) ∧
      2*R-M-2/(k:ℝ) ≤ objective blockRank blockEdges k y := by
  let keep (b : MeshBlock k) := RateTest b.val.2.2 s c t ∧ blockEdges b ≤ 2*k*blockRank b
  obtain ⟨y,hy,use,maximal⟩ := exists_supported_maximizer keep (@multiplicity k)
    catalogue_uses_slot blockRank blockEdges k
  refine ⟨y,hy,fun b hb => by by_contra no; exact (use b no ▸ hb).false,?_⟩
  apply le_of_tendsto' (((r.const_mul 2).sub cost).sub_const (2/(k:ℝ)))
  intro part
  have capacity : (finitePart F part).cycleMeasure ≤ volume := by
    apply le_trans _ cap
    intro A
    change (∑ i : ↥part, (typeCycles F) i) A ≤ Measure.sum (typeCycles F) A
    rw [Measure.finsetSum_apply, sum_coe_sort part (fun i => (typeCycles F) i A)]
    exact (ENNReal.sum_le_tsum _).trans (Measure.le_sum_apply _ _)
  obtain ⟨z,hz,ok,low⟩ := rounding_rateTest (finitePart F part) hk (fun i => h i) capacity
    (fun i => bound i) (fun i => test i)
  have le := low.trans (maximal z hz (fun b bad => le_antisymm
    (le_of_not_gt (fun pos => bad (ok b pos))) (hz.1 b)))
  change 2*(∑ i : ↥part, (typeRank F) i) - (∑ i : ↥part, (typeCost F) i) - 2/(k:ℝ) ≤ _ at le
  simpa only [sum_coe_sort] using le

end DistinctCycleLengths.Mesh.Poisson
