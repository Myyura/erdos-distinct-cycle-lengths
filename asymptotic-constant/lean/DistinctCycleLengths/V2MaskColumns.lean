module
public import DistinctCycleLengths.V2MaskAntichain

/-! Column e is the truth table of membership of edge e throughout the
binary cycle space. Appending a generator either repeats a column or
complements its upper half. Every position is tied to its actual word. -/
@[expose] public section
namespace DistinctCycleLengths.V2MaskGraph.Columns
open V2XorCatalogue

def stack (len low high : ℕ) := low % 2^len ||| (high <<< len)

theorem stack_low {i n : ℕ} (h : i < n) (a b : ℕ) :
    (stack n a b).testBit i = a.testBit i := by
  simp [stack,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,h,h.not_ge]

theorem stack_high {i n : ℕ} (h : n ≤ i) (a b : ℕ) :
    (stack n a b).testBit i = b.testBit (i-n) := by
  simp [stack,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,h,h.not_gt]

def column {m} (e : ℕ) : List (Fin m × ℕ) → ℕ
  | [] => 0
  | p::ps =>
    let size := 2^ps.length
    let c := column e ps
    stack size c (if p.2.testBit e then c ^^^ (2^size-1) else c)

theorem column_bit {m} (e : ℕ) (fs : List (Fin m × ℕ)) (i : ℕ) (h : i < (span fs).length) :
    (column e fs).testBit i = (span fs)[i].testBit e := by
  induction fs generalizing i with
  | nil => simp [span,column] at h ⊢
  | cons p ps ih =>
    change i < (span ps ++ (span ps).map (fun w => w ^^^ p.2)).length at h
    change _ = ((span ps ++ (span ps).map (fun w => w ^^^ p.2))[i]).testBit e
    have l := span_length ps
    by_cases lo : i < (span ps).length
    · rw [column,stack_low (l ▸ lo),List.getElem_append_left lo]
      exact ih i lo
    · have j : i-(span ps).length < (span ps).length := by
        simp only [List.length_append,List.length_map] at h
        omega
      have high : 2^ps.length ≤ i := by omega
      rw [column,stack_high high,List.getElem_append_right (Nat.le_of_not_gt lo),List.getElem_map,
          Nat.testBit_xor,← l]
      by_cases top : p.2.testBit e = true
      · simp [top,Nat.testBit_xor,j,ih _ j]
      · simp [Bool.eq_false_of_not_eq_true top,ih _ j]

def select : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x::xs, tape =>
    let rest := select xs (tape >>> 1)
    if tape.testBit 0 then x :: rest else rest

theorem select_eq (xs : List ℕ) (p : ℕ → Bool) (tape : ℕ)
    (bits : ∀ i (hi : i < xs.length), tape.testBit i = p xs[i]) :
    select xs tape = xs.filter p := by
  induction xs generalizing tape with
  | nil => rfl
  | cons x xs ih =>
    have head := bits 0 (by simp)
    have tail : select xs (tape >>> 1) = xs.filter p := by
      apply ih
      intro i hi
      have eq := bits (i+1) (by simpa)
      simpa [Nat.testBit_shiftRight, Nat.add_comm] using eq
    simp [select,tail,List.filter_cons,head]

end DistinctCycleLengths.V2MaskGraph.Columns
