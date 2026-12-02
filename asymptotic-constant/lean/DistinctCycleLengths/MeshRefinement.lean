module

public import DistinctCycleLengths.MeshSamples
public import Mathlib.Algebra.BigOperators.Field

/-! The finite LP comparison from a subdivision witness for each profitable
sample. All probability and capacity bounds refer to the actual mesh table. -/

@[expose] public section

namespace DistinctCycleLengths.Mesh

open Finset
open scoped BigOperators Classical
noncomputable section

def sampleProfit {k B : ℕ} (b : MeshBlock k) (x : Sample B b) (h : ℕ) : ℝ :=
  2 * (blockRank b : ℝ) / h - ((∑ e, edgeLength x e : ℕ) : ℝ) / (h : ℝ)^2

def refinementBound (k : ℕ) := 4*(4*k)^2

/-- Precisely the graph-realization part of refinement for nonnegative
samples. All coordinate choices and all multiplicities are specified. -/
def HasSubdivisionRows (k : ℕ) : Prop :=
  ∀ (b : MeshBlock k) (x : Sample (refinementBound k) b), 0 < sampleProfit b x (4*k) →
    ∃ u : MeshBlock (4*k), blockRank u = blockRank b ∧
      blockEdges u = ∑ e, edgeLength x e ∧
      ∀ j, multiplicity u j = sampleCount x (j.val+1)

theorem sampleCount_one {k B : ℕ} {b : MeshBlock k} (x : Sample B b) :
    sampleCount x 1 = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr fun s hs => ?_
  obtain ⟨hc, hsum⟩ := mem_filter.mp hs
  obtain ⟨e,he⟩ := card_pos.mp (cycle_size_pos hc)
  have hle := single_le_sum (f := edgeLength x) (fun e _ => Nat.zero_le _) he
  have htwo : 2 ≤ edgeLength x e := by simp [edgeLength, duration]; omega
  omega

private theorem mean_profit {k B : ℕ} (hk : 0 < k) (b : MeshBlock k) :
    2 * (blockRank b : ℝ) / k - (blockEdges b : ℝ) / (k : ℝ)^2 ≤
      4 * ∑ x : Sample B b, jointMass x * sampleProfit b x (4*k) := by
  have hc := expected_edges (B := B) b
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [sampleProfit, Nat.cast_mul, Nat.cast_ofNat, mul_sub, sum_sub_distrib]
  simp_rw [← mul_div_assoc, ← sum_div, ← sum_mul, sum_jointMass, one_mul]
  field_simp
  nlinarith

private theorem fill_loop {h : ℕ} (hh : 0 < h) {S : Type*} [Fintype S]
    (u : S → MeshBlock h) (w : S → ℝ) (hw : ∀ a, 0 ≤ w a)
    (cap : ∀ j, (∑ a, (multiplicity (u a) j : ℝ) * w a) ≤ if j.val = 0 then 0 else 1) :
    (2 / (h : ℝ) - 1 / (h : ℝ)^2) +
      (∑ a, (2*(blockRank (u a) : ℝ)/h - (blockEdges (u a) : ℝ)/(h:ℝ)^2)*w a) ≤ meshValue h := by
  let samples : Unit ⊕ S → MeshBlock h := Sum.elim (fun _ => loopBlock hh) u
  let weights : Unit ⊕ S → ℝ := Sum.elim (fun _ => 1) w
  have hw' (a) : 0 ≤ weights a := by cases a <;> simp [weights, hw]
  have cap' (j) : (∑ a, (multiplicity (samples a) j : ℝ) * weights a) ≤ 1 := by
    rw [Fintype.sum_sum_type]
    have hj := cap j
    by_cases h : j.val = 0 <;> simp [samples, weights, h] at hj ⊢ <;> linarith
  have hbound := meshValue_ge_samples samples weights hw' cap'
  simpa [Fintype.sum_sum_type, samples, weights] using hbound

/-- The positive samples are kept, and the vacant unit slot is filled with
the explicit loop. The sole remaining premise is a statement about graphs. -/
theorem fourfold_refinement_of_rows {k : ℕ} (hk : 0 < k) (rows : HasSubdivisionRows k) :
    meshValue k + (1/(2*(k:ℝ)) - 1/(16*(k:ℝ)^2)) ≤ meshValue (4*k) := by
  let B := refinementBound k
  let h := 4*k
  have hh : 0 < h := Nat.mul_pos (by decide) hk
  obtain ⟨y,hy,hval⟩ := meshValue_attained k
  let T := (b : MeshBlock k) × Sample B b
  let pay (a : T) := sampleProfit a.1 a.2 h
  let mass (a : T) := (4 * y a.1) * jointMass a.2
  have mn (a : T) : 0 ≤ mass a := mul_nonneg (mul_nonneg (by norm_num) (hy.1 _)) (jointMass_nonneg _)
  let posSet := univ.filter (fun a : T => 0 < pay a)
  have hp (a : ↥posSet) : 0 < pay a.val := (mem_filter.mp a.property).2
  choose u r m mult using fun a : ↥posSet => rows a.val.1 a.val.2 (hp a)
  have cap (j : Fin (4*h^2)) : (∑ a : ↥posSet, (multiplicity (u a) j : ℝ) * mass a.val) ≤
      if j.val = 0 then 0 else 1 := by
    simp_rw [mult]
    rw [sum_coe_sort posSet (fun a => (sampleCount a.2 (j.val+1) : ℝ) * mass a)]
    by_cases hj : j.val = 0
    · simp [hj, sampleCount_one]
    rw [ite_eq_right hj]
    calc
      _ ≤ ∑ a : T, (sampleCount a.2 (j.val+1) : ℝ) * mass a := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro a _ _; exact mul_nonneg (Nat.cast_nonneg _) (mn a)
      _ = 4 * ∑ b : MeshBlock k, y b * ∑ x : Sample B b, jointMass x * (sampleCount x (j.val+1) : ℝ) := by
        rw [Fintype.sum_sigma, mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [← mul_assoc, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        dsimp [mass]; ring
      _ ≤ 1 := by
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hj
        rw [hn]
        exact full_sample_capacity hy (show n+2 ≤ B by have := j.isLt; dsimp [B,h,refinementBound] at *; omega)
  have profit : meshValue k ≤ ∑ a : ↥posSet,
      (2 * (blockRank (u a) : ℝ) / h - (blockEdges (u a) : ℝ) / (h : ℝ)^2) * mass a.val := by
    simp_rw [r, m]
    change _ ≤ ∑ a : ↥posSet, pay a.val * mass a.val
    rw [sum_coe_sort posSet (fun a => pay a * mass a)]
    rw [← hval]
    calc
      _ ≤ ∑ b : MeshBlock k, (4 * ∑ x : Sample B b, jointMass x * sampleProfit b x h) * y b :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (mean_profit hk b) (hy.1 _)
      _ = ∑ a : T, pay a * mass a := by
        rw [Fintype.sum_sigma]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun x _ => ?_
        dsimp [mass,pay]; ring
      _ ≤ _ := by
        rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun a : T => 0 < pay a)
          (f := fun a => pay a * mass a)]
        apply add_le_of_nonpos_right
        exact sum_nonpos fun a ha => mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt (mem_filter.mp ha).2) (mn a)
  have filled := fill_loop hh u (fun a => mass a.val) (fun a => mn a.val) cap
  have hloop : 2/(h:ℝ) - 1/(h:ℝ)^2 = 1/(2*(k:ℝ)) - 1/(16*(k:ℝ)^2) := by
    simpa [h] using unit_loop_profit (k:ℝ)
  rw [hloop] at filled
  linarith

end
end DistinctCycleLengths.Mesh
