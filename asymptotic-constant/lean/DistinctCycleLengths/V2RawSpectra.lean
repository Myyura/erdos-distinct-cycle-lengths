module
public import DistinctCycleLengths.V2RawBasis

/-! Bit-column circuit tests on integer edge labels. The proposed cycles
are exactly the selected words of the binary fundamental cycle space.
A word survives the test iff it is nonzero and contains no strictly
smaller proposed cycle. -/
@[expose] public section
namespace DistinctCycleLengths.RawBasis

def words : List (Nat × Nat) → List Nat
  | [] => [0]
  | p::ps =>
    let ws := words ps
    ws ++ ws.map (fun w => w ^^^ p.2)

def chosen : List Nat → Nat → List Nat
  | [], _ => []
  | w::ws, t =>
    let tail := chosen ws (t >>> 1)
    if t.testBit 0 then w::tail else tail

def column (e : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p::ps =>
    let size := 2^ps.length
    let low := column e ps
    let high := if p.2.testBit e then low ^^^ (2^size-1) else low
    low % 2^size ||| (high <<< size)

def table (a : Shape) : List (Nat × Nat) :=
  (List.range a.edges.length).map (fun e => (e,column e a.basis))

def required (cap w : Nat) : List (Nat × Nat) → Nat
  | [] => cap
  | (e,c)::rest =>
    let tail := required cap w rest
    if w.testBit e then c &&& tail else tail

def extra (w : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (e,c)::rest =>
    let tail := extra w rest
    if w.testBit e then tail else c ||| tail

def strict (cap : Nat) (tab : List (Nat × Nat)) (w : Nat) : Nat :=
  required cap w tab &&& extra w tab

def union (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a::as => f a ||| union f as

def accept (cap : Nat) (tab : List (Nat × Nat)) (ws : List Nat) : Nat :=
  let nz := extra 0 tab
  nz ^^^ (nz &&& union (strict cap tab) ws)

def Shape.masks (a : Shape) (tape : Nat) := chosen (words a.basis) tape

def Shape.tapeOK (a : Shape) (tape : Nat) : Bool :=
  tape == accept (2^(2^a.basis.length)-1) (table a) (a.masks tape)

/-- The subcube starting at an arbitrary translate of the remaining
fundamental generators. A zero tape prunes the whole subtree. -/
def subcube : List (Nat × Nat) → Nat → Nat → List Nat
  | [], offset, tape => if tape.testBit 0 then [offset] else []
  | g::gs, offset, tape =>
    if tape = 0 then [] else
      subcube gs offset (tape % (2^(2^gs.length))) ++
      subcube gs (offset ^^^ g.2) (tape >>> (2^gs.length))

def scoreBlock (cap : Nat) (tab : List (Nat × Nat)) (fs : List (Nat × Nat))
    (offset tape : Nat) : Nat :=
  union (strict cap tab) (subcube fs offset tape)

end DistinctCycleLengths.RawBasis
