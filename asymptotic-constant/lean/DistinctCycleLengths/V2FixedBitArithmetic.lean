module
public import DistinctCycleLengths.V2FixedBitSlice
public import DistinctCycleLengths.V2RawSpectra

/-! Carry columns add nonnegative endpoint codes independently at every
candidate index. The final carry is kept so the arithmetic is exact. -/
@[expose] public section
namespace DistinctCycleLengths.FixedBitSlice

def bitValue (x j : Nat) : Nat := if x.testBit j then 1 else 0

def readColumns (j : Nat) : List Nat → Nat
  | [] => 0
  | c::cs => bitValue c j + 2*readColumns j cs

def carryColumn (x y c : Nat) := (x &&& y) ||| (x &&& c) ||| (y &&& c)

def adc : Nat → List Nat → List Nat → Nat → List Nat
  | 0, _, _, c => if c=0 then [] else [c]
  | n+1, xs, ys, c =>
    let x := xs.headD 0
    let y := ys.headD 0
    (x ^^^ y ^^^ c) :: adc n xs.tail ys.tail (carryColumn x y c)

def addColumns (xs ys : List Nat) := adc (max xs.length ys.length) xs ys 0

def digitColumns (c : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,w => (if w%2=1 then c else 0) :: digitColumns c n (w/2)

def weighted (width : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (c,w)::es => addColumns (digitColumns c width w) (weighted width es)

def matchingBits : List Nat → Nat → Nat → Nat
  | [], w, mask => if w=0 then mask else 0
  | c::cs,w,mask =>
    if mask=0 then 0 else
      let yes := mask &&& c
      matchingBits cs (w/2) (if w%2=1 then yes else mask ^^^ yes)

def countTape : Nat → Nat → Nat
  | 0,x => bitValue x 0
  | k+1,x =>
    if x=0 then 0 else
      let half := 2^k
      countTape k (x % 2^half) + countTape k (x >>> half)

def occurrences (depth base : Nat) (columns : List Nat) (tape a b : Nat) : Nat :=
  let forward := matchingBits columns (a+base*b) tape
  let reverse := if a=b then 0 else matchingBits columns (b+base*a) tape
  countTape depth (forward ||| reverse)

end DistinctCycleLengths.FixedBitSlice
