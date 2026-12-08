module
prelude
public import Init

/-! Integer tests for the tree cuts and fundamental chords of a labelled
graph. The endpoints in this presentation use zero-based vertex labels. -/
@[expose] public section
namespace DistinctCycleLengths.RawBasis

structure Shape where
  lastVertex : Nat
  edges : List (Nat × Nat)
  shores : List Nat
  basis : List (Nat × Nat)
  deriving Inhabited

namespace Shape

def endpoint (a : Shape) (i : Nat) : Nat × Nat :=
  let p := (a.edges[i]?).getD (0,0)
  (p.1 % (a.lastVertex+1), p.2 % (a.lastVertex+1))

def cutBit (a : Shape) (e f : Nat) : Bool :=
  let shore := (a.shores[e]?).getD 0
  let p := a.endpoint f
  shore.testBit p.1 != shore.testBit p.2

def degreeTerm (a : Shape) (w v i : Nat) : Nat :=
  if w.testBit i then
    let p := a.endpoint i
    (if p.1 = v then 1 else 0) + (if p.2 = v then 1 else 0)
  else 0

def degree (a : Shape) (w v : Nat) : Nat :=
  ((List.range a.edges.length).map (degreeTerm a w v)).sum

def treeCuts (a : Shape) : Bool :=
  (List.range a.lastVertex).all fun e =>
    (List.range a.lastVertex).all fun f => a.cutBit e f == (e == f)

def generator (a : Shape) (p : Nat × Nat) : Bool :=
  p.1 < a.edges.length && p.2 < 2^a.edges.length &&
    (List.range (a.lastVertex+1)).all (fun v => a.degree p.2 v % 2 == 0) &&
    (List.range a.edges.length).all
      (fun e => (p.2.testBit e && decide (a.lastVertex ≤ e)) == (e == p.1))

def checked (a : Shape) : Bool :=
  a.treeCuts && a.basis.all (generator a) &&
    (List.range a.edges.length).all (fun i => i < a.lastVertex || (a.basis.map Prod.fst).contains i)

end Shape
end DistinctCycleLengths.RawBasis
