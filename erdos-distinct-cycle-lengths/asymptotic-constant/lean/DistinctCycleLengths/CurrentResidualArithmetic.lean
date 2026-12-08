module
public import Mathlib.Data.Int.Basic

/-! Exact arithmetic for a quadratic residual expressed in Bernstein
coordinates on a length interval. All rows have the same denominator. -/
@[expose] public section
namespace DistinctCycleLengths.CurrentResidual

def scale : ℕ := 10^30
def denominator : ℕ := 72 * 2^47 * scale^3

structure Row where
  lo : ℕ
  hi : ℕ
  left : ℕ
  middle : ℕ
  right : ℕ
  bin : ℕ

structure Totals where
  credit : ℤ
  demand : ℕ
  supply : ℕ
deriving DecidableEq, Repr

def Totals.add (x y : Totals) : Totals :=
  ⟨x.credit+y.credit, x.demand+y.demand, x.supply+y.supply⟩

def Row.Valid (r : Row) : Prop :=
  r.lo < r.hi ∧ r.hi * 3200000 ≤ 102401579 * scale ∧ r.bin ≤ 47 ∧
    (r.bin = 0 ∨ 2*(r.bin+1)*scale ≤ 3*r.lo) ∧ 3*r.hi ≤ 2*(r.bin+2)*scale

instance (r : Row) : Decidable r.Valid := by unfold Row.Valid; infer_instance

def Row.width (r : Row) := r.hi - r.lo
def Row.controlSum (r : Row) := r.left+r.middle+r.right

/-- The three Bernstein polynomials have equal integral, and their
first moments on the unit interval are respectively 1/12, 2/12, 3/12. -/
def Row.totals (r : Row) : Totals :=
  let q : ℕ := 2^(47-r.bin)
  let width := r.width
  let controls := r.controlSum
  let mass := width * controls
  let moment := width * (4*r.lo*controls + width*(r.left+2*r.middle+3*r.right))
  ⟨(q:ℤ)*((8*(6+2*r.bin)*mass*scale:ℕ) - (6*moment:ℕ):ℤ),
    if r.bin < 2 then 0 else q*24*r.bin*mass*scale,
    if 4*scale ≤ 3*r.lo ∧ 300*r.hi ≤ 403*scale then 24*2^47*mass*scale else 0⟩

def totals : List Row → Totals
  | [] => ⟨0,0,0⟩
  | r::rs => r.totals.add (totals rs)

theorem totals_append (xs ys : List Row) : totals (xs++ys) = (totals xs).add (totals ys) := by
  induction xs with
  | nil => simp [totals,Totals.add]
  | cons r rs ih => simp only [List.cons_append,totals,ih,Totals.add,Int.add_assoc,Nat.add_assoc]

/-- The intervals appear in length order. Adjacent rows may share an
endpoint, and inward rounding may leave a gap. -/
def orderedCheck (start : ℕ) (rs : List Row) (stop : ℕ) : Bool :=
  match rs with
  | [] => start == stop
  | r::tail => decide (start ≤ r.lo ∧ r.left ≤ scale ∧ r.middle ≤ scale ∧ r.right ≤ scale) &&
      orderedCheck r.hi tail stop

theorem ordered_append {a b c : ℕ} {xs ys : List Row}
    (hx : orderedCheck a xs b = true) (hy : orderedCheck b ys c = true) :
    orderedCheck a (xs++ys) c = true := by
  induction xs generalizing a with
  | nil => simp only [orderedCheck,beq_iff_eq] at hx; simpa [hx] using hy
  | cons r rs ih =>
    simp only [orderedCheck,Bool.and_eq_true] at hx
    simp only [List.cons_append,orderedCheck,Bool.and_eq_true]
    exact ⟨hx.1,ih hx.2⟩

end DistinctCycleLengths.CurrentResidual
