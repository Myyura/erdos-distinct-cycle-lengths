module
public import Mathlib.Data.Int.Basic

/-! A pass over the original coarse register identifies each fixed residual
with the units used for the independent quadratic-maximum checks. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile

def readsCaps (cap : Nat → Nat) (k : Nat) : List (Int × Int) → Option Nat
  | [] => some k
  | (_,v)::cs => if (cap k : Int) = 10^23-v then readsCaps cap (k+1) cs else none

theorem reads_append (cap : Nat → Nat) (i j k : Nat) (xs ys : List (Int × Int))
    (left : readsCaps cap i xs = some j) (right : readsCaps cap j ys = some k) :
    readsCaps cap i (xs++ys) = some k := by
  induction xs generalizing i with
  | nil => simp [readsCaps] at left; exact left ▸ right
  | cons p xs ih =>
    simp only [readsCaps,List.cons_append] at left ⊢
    split at left <;> rename_i h
    · rw [ite_eq_left h]; exact ih _ left
    · contradiction

theorem reads_split (cap : Nat → Nat) (start mid stop off len : Nat) (cs : List (Int × Int))
    (left : readsCaps cap start ((cs.drop off).take len) = some mid)
    (right : readsCaps cap mid (cs.drop (off+len)) = some stop) :
    readsCaps cap start (cs.drop off) = some stop := by
  have post : readsCaps cap mid ((cs.drop off).drop len) = some stop := by
    simpa only [List.drop_drop] using right
  simpa only [List.take_append_drop] using reads_append cap start mid stop _ _ left post

theorem reads_congr (src dest : Nat → Nat) (k z : Nat) (cs : List (Int × Int))
    (eq : ∀ i, k≤i → i<k+cs.length → src i=dest i)
    (ok : readsCaps src k cs = some z) : readsCaps dest k cs = some z := by
  induction cs generalizing k with
  | nil => exact ok
  | cons p cs ih =>
    have e := eq k (le_refl _) (by simp)
    simp only [readsCaps,e] at ok ⊢
    split at ok <;> rename_i h
    · rw [ite_eq_left h]
      apply ih (k+1) _ ok
      intro x hx he
      exact eq _ (by omega) (by simp only [List.length_cons]; omega)
    · contradiction

end DistinctCycleLengths.V2K14.Ledger.FixedProfile
