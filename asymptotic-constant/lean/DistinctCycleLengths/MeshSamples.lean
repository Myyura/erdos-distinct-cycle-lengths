module

public import DistinctCycleLengths.MeshRefineCapacity
public import DistinctCycleLengths.MeshLoopBlock
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Fourfold smoothing on the actual labelled blocks of the finite program. -/

@[expose] public section

namespace DistinctCycleLengths.Mesh

open Finset
open scoped BigOperators
noncomputable section
open scoped Classical

abbrev Arm {k : ℕ} (b : MeshBlock k) := Fin b.val.1.val × Bool
abbrev Sample {k : ℕ} (B : ℕ) (b : MeshBlock k) := Arm b → Fin (B+1)
abbrev Occurrence (k : ℕ) := (b : MeshBlock k) × ↥(cycles b.val.2.2)

/-- The two independent geometric lengths assigned to an edge. -/
def edgeLength {k B : ℕ} {b : MeshBlock k} (x : Sample B b) (e : Fin b.val.1.val) :=
  duration (x (e,false)) + duration (x (e,true))

def arms {k : ℕ} (c : Occurrence k) : Finset (Arm c.1) := c.2.val ×ˢ (univ : Finset Bool)

theorem arms_size {k : ℕ} (c : Occurrence k) : (arms c).card = 2*c.2.val.card := by
  rw [arms, card_product, card_univ, Fintype.card_bool, Nat.mul_comm]

theorem cycle_size_pos {m n : ℕ} {G : Edges m n} {s : Finset (Fin m)} (hc : s ∈ cycles G) :
    0 < s.card := by
  by_contra! hn
  have hz := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
  subst s
  simp [cycles, isCycleSet, connectedOn, support] at hc

theorem arms_length {k B : ℕ} (c : Occurrence k) (x : Sample B c.1) :
    ∑ i : ↥(arms c), duration (x i) = ∑ e ∈ c.2.val, edgeLength x e := by
  rw [sum_coe_sort (arms c) (fun i => duration (x i))]
  rw [arms, sum_product]
  simp [edgeLength, Nat.add_comm]

theorem edgeLength_pos {k B : ℕ} {b : MeshBlock k} (x : Sample B b) (e : Fin b.val.1.val) :
    0 < edgeLength x e := by simp [edgeLength, duration]

theorem expected_edges {k B : ℕ} (b : MeshBlock k) :
    (∑ x : Sample B b, jointMass x * (∑ e, edgeLength x e : ℕ)) ≤ 4 * blockEdges b := by
  have h := expected_total (I := Arm b) (B := B)
  have he (x : Sample B b) : (∑ e, edgeLength x e : ℕ) = ∑ i : Arm b, duration (x i) := by
    simp [edgeLength, Fintype.sum_prod_type, Nat.add_comm]
  simp_rw [he, Nat.cast_sum]
  rw [h]
  simp only [Arm, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  unfold blockEdges
  nlinarith [mul_nonneg (Nat.cast_nonneg b.val.1.val : (0 : ℝ) ≤ _) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) B)]

def sampleCount {k B : ℕ} {b : MeshBlock k} (x : Sample B b) (t : ℕ) :=
  ((cycles b.val.2.2).filter (fun s => ∑ e ∈ s, edgeLength x e = t)).card

theorem sampleCount_expand {k B : ℕ} {b : MeshBlock k} (x : Sample B b) (t : ℕ) :
    (sampleCount x t : ℝ) = ∑ c : ↥(cycles b.val.2.2),
      if ∑ e ∈ c.val, edgeLength x e = t then 1 else 0 := by
  rw [sum_coe_sort (cycles b.val.2.2) (fun s => if ∑ e ∈ s, edgeLength x e = t then (1 : ℝ) else 0)]
  simp [sampleCount]

theorem old_slot {k : ℕ} (y : MeshBlock k → ℝ) (hy : y ∈ feasible multiplicity) (j : ℕ) :
    (∑ c : Occurrence k with c.2.val.card = j, y c.1) ≤ 1 := by
  rw [sum_filter, Fintype.sum_sigma]
  have same (b : MeshBlock k) :
      (∑ c : ↥(cycles b.val.2.2), if c.val.card = j then y b else 0) =
      (cycleCount b.val.2.2 j : ℝ) * y b := by
    rw [sum_coe_sort (cycles b.val.2.2) (fun s => if s.card = j then y b else 0)]
    simp [cycleCount, ← sum_filter, nsmul_eq_mul]
  simp_rw [same]
  by_cases h : 0 < j ∧ j ≤ 4*k^2
  · let u : Fin (4*k^2) := ⟨j-1, by omega⟩
    convert hy.2 u using 1
    simp [slotLoad, multiplicity, u, Nat.sub_add_cancel h.1]
  · have empty (b : MeshBlock k) : cycleCount b.val.2.2 j = 0 := by
      apply card_eq_zero.mpr
      refine eq_empty_iff_forall_notMem.mpr fun s hs => ?_
      obtain ⟨hc, hej⟩ := mem_filter.mp hs
      have hpos := cycle_size_pos hc
      have hle := card_le_univ s
      have hb := b.val.1.isLt
      simp only [Fintype.card_fin] at hle
      omega
    simp [empty]

/-- The complete (unfiltered) output law respects every slot from 2 up to
the truncation threshold. Deleting unfavorable samples can only reduce it. -/
theorem full_sample_capacity {k B n : ℕ} {y : MeshBlock k → ℝ} (hy : y ∈ feasible multiplicity)
    (hn : n+2 ≤ B) :
    4 * (∑ b : MeshBlock k, y b * ∑ x : Sample B b, jointMass x * (sampleCount x (n+2) : ℝ)) ≤ 1 := by
  have h := sampled_cycle_capacity (fun c : Occurrence k => Arm c.1) arms (fun c => c.2.val.card)
    arms_size (fun c => y c.1) (fun c => hy.1 c.1) (fun c => cycle_size_pos c.2.property)
    (old_slot y hy) hn
  simp_rw [arms_length] at h
  rw [Fintype.sum_sigma] at h
  apply le_trans _ h
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun b _ => ?_
  dsimp only at *
  rw [← mul_sum]
  congr 1
  simp_rw [sampleCount_expand, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]

end
end DistinctCycleLengths.Mesh
