module
public import DistinctCycleLengths.V2RawSpectra

/-! A group lists the positions of the cycles having the same two
unordered slot endpoints. The occupied-bit check prevents repetitions. -/
@[expose] public section
namespace DistinctCycleLengths.RawBasis

structure BandGroup where
  ends : Nat × Nat
  indices : List Nat
  deriving Inhabited

def wordAt : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | g::gs, i =>
    let half := 2^gs.length
    if i < half then wordAt gs i else wordAt gs (i-half) ^^^ g.2

def sumEnds (weights : List (Nat × Nat)) (mask : Nat) : Nat × Nat :=
  match weights with
  | [] => (0,0)
  | (l,r)::xs =>
    let tail := sumEnds xs (mask >>> 1)
    if mask.testBit 0 then (l+tail.1,r+tail.2) else tail

def slots (factor : Nat) (weights : List (Nat × Nat)) (mask : Nat) : Nat × Nat :=
  let e := sumEnds weights mask
  (factor*min e.1 e.2, factor*max e.1 e.2)

def marks (xs : List Nat) (used : Nat) : Option Nat :=
  match xs with
  | [] => some used
  | i::is =>
    if used.testBit i then none else marks is (used ||| (2^i))

theorem marks_append (xs ys : List Nat) (start middle stop : Nat)
    (first : marks xs start = some middle) (second : marks ys middle = some stop) :
    marks (xs ++ ys) start = some stop := by
  induction xs generalizing start with
  | nil => simp [marks] at first; simpa [first] using second
  | cons x xs ih =>
    simp only [List.cons_append,marks] at first ⊢
    split at first
    · contradiction
    · rename_i fresh
      simp only [fresh, Bool.false_eq_true, ↓reduceIte]
      exact ih _ first

def indices : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,t =>
    let tail := (indices n (t >>> 1)).map Nat.succ
    if t.testBit 0 then 0::tail else tail

def groupCheck (n : Nat) (f : Nat → Nat × Nat) (g : BandGroup) : Bool :=
  g.indices.all fun i => i < n && f i == g.ends

end DistinctCycleLengths.RawBasis
