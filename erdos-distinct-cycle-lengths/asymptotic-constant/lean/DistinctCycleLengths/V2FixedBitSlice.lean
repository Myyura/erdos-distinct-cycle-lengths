module
public import Init

/-! Parallel cut and endpoint tests on an interval of fundamental-cycle
words. Bit i of every column belongs to candidate i. The connectivity
certificate may use any vertex shore on each candidate. -/
@[expose] public section
namespace DistinctCycleLengths.FixedBitSlice

structure Arc where
  src : Nat
  dst : Nat
  bits : Nat
  deriving Inhabited

def unions {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | e::es => f e ||| unions f es

def flag (ss : Array Nat) (v : Nat) := (ss[v]?).getD 0

def hasEdge (arcs : List Arc) := unions Arc.bits arcs
def inside (arcs : List Arc) (ss : Array Nat) := unions (fun e => e.bits &&& flag ss e.src) arcs
def outside (cap : Nat) (arcs : List Arc) (ss : Array Nat) :=
  unions (fun e => e.bits &&& (cap ^^^ flag ss e.src)) arcs
def crossing (arcs : List Arc) (ss : Array Nat) :=
  unions (fun e => e.bits &&& (flag ss e.src ^^^ flag ss e.dst)) arcs

def keep (cap : Nat) (arcs : List Arc) (ss : Array Nat) : Nat :=
  let bad := (inside arcs ss &&& outside cap arcs ss) &&& (cap ^^^ crossing arcs ss)
  let nz := hasEdge arcs
  nz ^^^ (nz &&& bad)

def paint (a : Array Nat) (i bits : Nat) := a.setIfInBounds i (flag a i ||| bits)

def activeVertices (n : Nat) (es : List Arc) :=
  es.foldl (fun v e => paint (paint v e.src e.bits) e.dst e.bits) (Array.replicate n 0)

def seeds (active : Array Nat) (cap : Nat) :=
  (active.foldl (fun (state : Nat × Array Nat) c =>
    (state.1 ||| c,state.2.push (c &&& (cap ^^^ state.1)))) (0,#[])).2

def spread (es : List Arc) (start : Array Nat) : Array Nat :=
  es.foldl (fun v e =>
    let join := (flag v e.src ||| flag v e.dst) &&& e.bits
    paint (paint v e.src join) e.dst join) start

def flood (es : List Arc) : Nat → Array Nat → Array Nat
  | 0,v => v
  | n+1,v => let next := spread es v; if next=v then v else flood es n next

def candidateTape (vertices cap : Nat) (es : List Arc) : Nat :=
  keep cap es (flood es vertices (seeds (activeVertices vertices es) cap))

end DistinctCycleLengths.FixedBitSlice
