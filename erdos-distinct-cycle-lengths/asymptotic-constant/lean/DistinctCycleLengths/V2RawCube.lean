module
public import DistinctCycleLengths.V2RawSpectra
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.List.Basic

/-! Subcube arithmetic for certifying a large binary cycle space in bounded
pieces. A certificate records only the bitwise union of strict supersets
contributed by each piece. -/
@[expose] public section
namespace DistinctCycleLengths.RawBasis

theorem words_length (fs : List (Nat × Nat)) : (words fs).length = 2^fs.length := by
  induction fs with
  | nil => rfl
  | cons p fs ih => simp [words,ih,Nat.pow_succ,Nat.mul_two]

private theorem chosen_zero (xs : List Nat) : chosen xs 0 = [] := by
  induction xs <;> simp_all [chosen]

private theorem chosen_congr (xs : List Nat) (t u : Nat)
    (bits : ∀ i < xs.length, t.testBit i = u.testBit i) : chosen xs t = chosen xs u := by
  induction xs generalizing t u with
  | nil => rfl
  | cons x xs ih =>
    have head := bits 0 (by simp)
    have tail := ih (t >>> 1) (u >>> 1) (by
      intro i hi
      simpa [Nat.testBit_shiftRight,Nat.add_comm] using bits (i+1) (by simpa using hi))
    simp [chosen,tail,head]

private theorem chosen_low (xs : List Nat) (t : Nat) :
    chosen xs (t % 2^xs.length) = chosen xs t := by
  apply chosen_congr
  intro i hi
  simp [Nat.testBit_mod_two_pow,hi]

private theorem chosen_append (xs ys : List Nat) (t : Nat) :
    chosen (xs ++ ys) t = chosen xs t ++ chosen ys (t >>> xs.length) := by
  induction xs generalizing t with
  | nil => simp [chosen]
  | cons x xs ih =>
    have shift := Nat.shiftRight_add t 1 xs.length
    rw [Nat.add_comm] at shift
    simp only [List.cons_append,chosen,ih,List.length_cons]
    rw [shift]
    split <;> rfl

theorem subcube_correct (fs : List (Nat × Nat)) (off t : Nat) :
    subcube fs off t = chosen ((words fs).map (fun w => off ^^^ w)) t := by
  induction fs generalizing off t with
  | nil => simp [words,chosen,subcube]
  | cons p fs ih =>
    by_cases z : t=0
    · simp [z,subcube,chosen_zero]
    · rw [subcube]
      split
      · contradiction
      simp only [words,List.map_append,List.map_map,chosen_append,List.length_map,words_length]
      rw [ih,ih]
      have low := chosen_low ((words fs).map (fun w => off ^^^ w)) t
      simp only [List.length_map,words_length] at low
      rw [low]
      congr 2
      apply List.map_congr_left
      intro w _
      simp [Nat.xor_assoc,Nat.xor_comm p.2 w]

theorem union_append (f : Nat → Nat) (xs ys : List Nat) :
    union f (xs ++ ys) = union f xs ||| union f ys := by
  induction xs with
  | nil => simp [union]
  | cons x xs ih => simp [union,ih,Nat.or_assoc]

theorem score_split (cap : Nat) (tab : List (Nat × Nat)) (g : Nat × Nat)
    (fs : List (Nat × Nat)) (off t : Nat) (nz : t ≠ 0) :
    scoreBlock cap tab (g::fs) off t =
      scoreBlock cap tab fs off (t % 2^(2^fs.length)) |||
      scoreBlock cap tab fs (off ^^^ g.2) (t >>> (2^fs.length)) := by
  simp [scoreBlock,subcube,nz,union_append]

theorem tape_of_score (a : Shape) (t cap u : Nat) (tab : List (Nat × Nat))
    (hc : cap = 2^(2^a.basis.length)-1) (ht : table a = tab)
    (sc : scoreBlock cap tab a.basis 0 t = u)
    (final : extra 0 tab ^^^ (extra 0 tab &&& u) = t) : a.tapeOK t := by
  simp [scoreBlock,subcube_correct] at sc
  simpa [Shape.tapeOK,Shape.masks,accept,←hc,ht,sc] using final.symm

end DistinctCycleLengths.RawBasis
