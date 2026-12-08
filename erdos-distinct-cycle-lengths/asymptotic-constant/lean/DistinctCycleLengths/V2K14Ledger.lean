module
public import DistinctCycleLengths.V2Packing

/-! The integer sweep in the final K14 certificate. The scan tests the
running load against the residual capacity at every cell. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger

def minimumSlack : ℤ := 19685128160025

def scan (x : ℤ) : List (ℤ × ℤ) → Option ℤ
  | [] => some x
  | (δ,c)::cs => if 0 ≤ x+δ ∧ x+δ+minimumSlack ≤ c then scan (x+δ) cs else none

def Scan (x : ℤ) (cs : List (ℤ × ℤ)) (y : ℤ) : Prop := scan x cs = some y
instance (x cs y) : Decidable (Scan x cs y) := inferInstanceAs (Decidable (scan x cs = some y))

theorem scan_append {s t u : ℤ} {xs ys : List (ℤ × ℤ)} (left : Scan s xs t) (right : Scan t ys u) :
    Scan s (xs++ys) u := by
  induction xs generalizing s with
  | nil => change some s = some t at left; cases left; exact right
  | cons x xs ih =>
    obtain ⟨d,c⟩ := x
    unfold Scan at left ⊢
    simp only [List.cons_append,scan] at left ⊢
    split at left <;> rename_i h
    · rw [ite_eq_left h]; exact ih left
    · contradiction

/-- Under every checked prefix the next physical length cell has the
indicated margin, in units of 10⁻²³. -/
theorem scan_cell {x y d c : ℤ} (pre post : List (ℤ × ℤ))
    (ok : Scan x (pre++(d,c)::post) y) :
    let current := x+(pre.map Prod.fst).sum+d
    0 ≤ current ∧ current+minimumSlack ≤ c := by
  induction pre generalizing x with
  | nil =>
    simp only [List.nil_append,Scan,scan] at ok
    split at ok <;> simp_all
  | cons row tail ih =>
    obtain ⟨e,k⟩ := row
    simp only [List.cons_append,Scan,scan] at ok
    split at ok
    · simpa only [List.map_cons,List.sum_cons,add_assoc] using ih ok
    · contradiction

structure Totals where
  roles : ℕ
  profit : ℤ
  head : ℤ
  demand : ℤ
deriving DecidableEq

def add (x y : Totals) : Totals := ⟨x.roles+y.roles,x.profit+y.profit,x.head+y.head,x.demand+y.demand⟩
def total : List Totals → Totals
  | [] => ⟨0,0,0,0⟩
  | x::xs => add x (total xs)

theorem total_append (xs ys : List Totals) : total (xs++ys) = add (total xs) (total ys) := by
  induction xs with
  | nil => cases eq : total ys; simp [total,add,eq]
  | cons x xs ih => simp only [List.cons_append,total,ih,add,add_assoc]

def target : ℚ := 78575022392735110572620807124652450667/31665934879948800000000000000000000000

theorem coefficient_lt_from_profit
    (h : (target:ℝ) ≤ sharpCoefficient^2) : 1.575237708669818346654938 < sharpCoefficient := by
  have pos := coefficient_bounds.1
  have sq : (1.575237708669818346654938:ℝ)^2 < (target:ℝ) := by norm_num [target]
  nlinarith

end DistinctCycleLengths.V2K14.Ledger
