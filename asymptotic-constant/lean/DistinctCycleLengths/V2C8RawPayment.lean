module
public import DistinctCycleLengths.V2C8Physical
public import DistinctCycleLengths.V2C8Interpolation

/-! Soundness of the finite graph checker. The input is the same packed
physical edge list used by the diagonal catalogue. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
open Finset Mesh V2XorCatalogue V2C8Raw
noncomputable section

private theorem ordered_lower {c : ℕ} {xs : List ℕ} (h : ordered c xs) :
    ∀ x ∈ xs, c < mask x := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact h.1
    · exact h.1.trans (ih h.2 _ hy)

private theorem distinct_masks {prev : ℕ} {xs : List ℕ} (h : ordered prev xs) :
    (xs.map mask).Nodup := by
  induction xs generalizing prev with
  | nil => simp
  | cons x xs ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
    exact ⟨fun y hy eq => (ordered_lower h.2 _ hy).ne eq.symm,ih h.2⟩

private theorem equal_masks {m a b : ℕ} (ha : a<2^m) (hb : b<2^m)
    (h : decode m a = decode m b) : a=b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i<m
  · have eq := Finset.ext_iff.mp h ⟨i,inside⟩
    simpa [decode] using eq
  · have large : m ≤ i := by omega
    rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) large)),
      Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) large))]

private theorem sum_total (xs : List ℕ) (f : ℕ → ℕ) :
    total f xs = ∑ i : Fin xs.length, f xs[i] := by
  rw [←List.sum_ofFn]; exact congrArg List.sum (List.ofFn_getElem_eq_map xs f).symm

theorem check_sound {g d : ℕ} {xs : List ℕ} (ok : check g d xs = true) :
    (kernelFromPacked g).paid := by
  classical
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨hd,sorted⟩,localOK⟩,unit⟩,budget⟩ := ok
  have small (i : Fin xs.length) : mask xs[i] < 2^(size g) := by
    have accepted :=  (localOK xs[i] (by simp)).1
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).2
  apply finite_payment (m:=size g) (n:=order g) (kernelFromPacked g).graph (fun i : Fin xs.length => decode (size g) (mask xs[i]))
    (fun i => (V2C8Raw.weight xs[i]:ℚ)/d) (fun i => (V2C8Raw.height xs[i]:ℚ)/hScale)
  · exact fun i => geometry (localOK xs[i] (by simp)).1
  · intro i j eq
    have nd := distinct_masks sorted
    rw [←List.ofFn_getElem_eq_map xs mask,List.nodup_ofFn] at nd
    exact nd (equal_masks (small i) (small j) eq)
  · exact fun i => amount_paid hd (localOK xs[i] (by simp)).2
  · intro e
    have q := congrArg (fun n : ℕ => n / (d:ℚ)) (unit e.val e.isLt)
    have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [sum_total] at q
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,div_self hd'] at q
    rw [Finset.sum_div] at q
    have mem (i : Fin xs.length) : e ∈ decode (size g) (mask xs[i]) ↔ (mask xs[i]).testBit e.val = true :=
      Finset.mem_filter.trans (and_iff_right (mem_univ _))
    simp_rw [mem]
    simpa [ite_div] using q
  · rw [sum_total] at budget
    have q := (Nat.cast_le (α:=ℚ)).mpr budget
    push_cast at q
    rw [←Finset.sum_div]
    apply (le_div_iff₀ (show (0:ℚ)<hScale by norm_num [hScale])).mpr
    linarith

end
end DistinctCycleLengths.V2.TwoState.Hull.Kernels.DiagonalScalar
