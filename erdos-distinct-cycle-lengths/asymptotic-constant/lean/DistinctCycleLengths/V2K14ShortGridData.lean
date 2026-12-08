module
public import DistinctCycleLengths.V2K14LedgerCells00
public import DistinctCycleLengths.V2K14LedgerCells01
public import DistinctCycleLengths.V2K14LedgerCells02
public import DistinctCycleLengths.V2K14LedgerCells03

/-! Direct integer check of the first 895 cells of the existing K14 sweep. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.Short
open Finset

def stop : Fin 4 → ℕ := ![888,892,894,895]
def weight : Fin 4 → ℕ := ![99,10900,54000,35000]
def units (i : ℕ) : ℕ := ∑ j : Fin 4, if i<stop j then weight j else 0

def checkPrefix (n offset : ℕ) (x : ℤ) (cs : List (ℤ × ℤ)) : Bool :=
  match n,cs with
  | 0,_ => true
  | _+1,[] => false
  | n+1,(d,c)::ys => decide (x+d+10^18*(units offset:ℤ) ≤ c) &&
      checkPrefix n (offset+1) (x+d) ys

theorem check_append (n offset : ℕ) (x : ℤ) (xs ys : List (ℤ × ℤ)) (hn : n ≤ xs.length) :
    checkPrefix n offset x (xs++ys) = checkPrefix n offset x xs := by
  induction n generalizing offset x xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => simp at hn
    | cons r xs =>
      obtain ⟨d,c⟩ := r
      simp only [List.cons_append,checkPrefix]
      rw [ih _ _ xs (by simpa using hn)]

def initialCells := cells0 ++ cells1 ++ cells2 ++ cells3
theorem prefix_length : 895 ≤ initialCells.length := by decide +kernel
set_option maxRecDepth 6000 in
theorem initial_checked : checkPrefix 895 0 0 initialCells = true := by decide +kernel

end DistinctCycleLengths.V2K14.Ledger.Short
