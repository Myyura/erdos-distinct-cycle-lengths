module
public import DistinctCycleLengths.V2K14MovingWord

/-! Compare the actual successive register values with the digits of a
nonnegative integer; each accepted step advances one base-2^96 digit. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram

def scanDigits (w : Nat) (x : Int) : List (Int × Int) → Option (Nat × Int)
  | [] => some (w,x)
  | (d,_)::cs => if x+d = (w % radix : Nat) then scanDigits (w / radix) (x+d) cs else none

theorem digitScan_append (w v h : Nat) (x y z : Int) (xs ys : List (Int × Int))
    (left : scanDigits w x xs = some (v,y)) (right : scanDigits v y ys = some (h,z)) :
    scanDigits w x (xs++ys) = some (h,z) := by
  induction xs generalizing w x with
  | nil => simp [scanDigits] at left; obtain ⟨rfl,rfl⟩ := left; exact right
  | cons p xs ih =>
    obtain ⟨d,c⟩ := p
    simp only [scanDigits,List.cons_append] at left ⊢
    split at left <;> rename_i cond
    · rw [ite_eq_left cond]; exact ih _ _ left
    · contradiction

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
