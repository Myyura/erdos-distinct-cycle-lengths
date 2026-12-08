module
public import DistinctCycleLengths.V2C8Raw

/-! Integer score and full Walsh transform for the Appendix C finite sources. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Walsh
inductive Cube : Nat → Type where
  | leaf (a : Int) : Cube 0
  | node {k : Nat} (left right : Cube k) : Cube (k+1)

def zeros : (k : Nat) → Cube k
  | 0 => .leaf 0
  | k+1 => let z := zeros k; .node z z

def pair (f : Int → Int → Int) : {k : Nat} → Cube k → Cube k → Cube k
  | 0,.leaf a,.leaf b => .leaf (f a b)
  | _+1,.node l r,.node h j => .node (pair f l h) (pair f r j)

def transform : {k : Nat} → Cube k → Cube k
  | 0,.leaf a => .leaf a
  | _+1,.node a b =>
    let l := transform a
    let r := transform b
    .node (pair (·+·) l r) (pair (·-·) l r)

variable {m : Nat}

def read (a : Nat) : (xs : List (Fin m)) → Cube xs.length → Int
  | [],.leaf v => v
  | e::es,.node l r => if a.testBit e.val then read a es r else read a es l

def insert (word : Nat) (w : Int) : (xs : List (Fin m)) → Cube xs.length → Cube xs.length
  | [],.leaf a => .leaf (a+w)
  | e::es,.node l r =>
    if word.testBit e.val then .node l (insert word w es r) else .node (insert word w es l) r

def check (upper : Int) : {k : Nat} → Bool → Cube k → Bool
  | 0,skip,.leaf v => skip || decide (v≤upper)
  | _+1,skip,.node l r => check upper skip l && check upper false r

def data (xs : List (Fin m)) (rows : List (Nat × Nat)) : Cube xs.length :=
  rows.foldl (fun t p => insert p.1 p.2 xs t) (zeros xs.length)

def good (xs : List (Fin m)) (den : Nat) (rows : List (Nat × Nat)) : Bool :=
  check ((rows.map (fun p => (p.2:Int))).sum-2*den) true (transform (data xs rows))

end DistinctCycleLengths.V2.TwoState.Hull.Walsh

namespace DistinctCycleLengths.V2.TwoState.Hull.ReserveArithmetic

def shift (d x : Nat) := (d/x).log2
def massOK (d x : Nat) : Bool := 0<x && 2*x≤d && 2^(shift d x)*x≤d

def lowerHeight (d x : Nat) : Nat :=
  let s := shift d x
  let u := 2^s*x
  let a := d-u
  let b := d+u
  1000000*x*(7*(10903+5097*s)*b^3+101940*a*b^2+33980*a^3)/(42000*d*b^3)

def scoreOK (m n d : Nat) (rs : List (Nat × Nat)) : Bool :=
  let rank : Int := (m:Int)-n+1
  (12000*rank+1097*(rank-2))*1000000≤6000*((rs.map (fun p => (lowerHeight d p.2:Int))).sum)

end DistinctCycleLengths.V2.TwoState.Hull.ReserveArithmetic

namespace DistinctCycleLengths.V2.TwoState.Hull.ReserveRows

structure Chart where
  chords : List Nat
  sides : List Nat
  words : List Nat

def Chart.indices (a : Chart) (m : Nat) : List (Fin m) :=
  a.chords.filterMap (fun e => if h : e<m then some ⟨e,h⟩ else none)

def Chart.basis (a : Chart) (m : Nat) := (a.indices m).zip a.words

def pairs (xs : List Nat) := xs.map (fun c => (V2C8Raw.mask c,V2C8Raw.weight c))

def cutCheck {m n : Nat} (G : Fin m → Fin n × Fin n) (a : Chart) (e f : Fin m) : Bool :=
  let A := a.sides[e.val]?.getD 0
  (A.testBit (G f).1.val != A.testBit (G f).2.val) == (e==f)

def bitDegree {m n : Nat} (G : Fin m → Fin n × Fin n) (word : Nat) (v : Fin n) : Nat :=
  (List.ofFn (fun i : Fin m => if word.testBit i.val then
    (if (G i).1=v then 1 else 0)+(if (G i).2=v then 1 else 0) else 0)).sum

def topologyCheck {m n : Nat} (G : Fin m → Fin n × Fin n) (a : Chart) : Bool :=
  let cs := a.indices m
  let es := List.finRange m
  decide cs.Nodup &&
    es.all (fun e => cs.contains e || es.all (fun f => cs.contains f || cutCheck G a e f)) &&
    (a.basis m).all (fun p => (List.finRange n).all (fun v => bitDegree G p.2 v%2==0) &&
      es.all (fun e => (p.2.testBit e.val && cs.contains e)==(e==p.1))) &&
    cs.all (fun e => (a.basis m).any (fun p => p.1==e))

def packedEndpoints (g : Nat) (e : Fin (V2C8Raw.size g)) :
    Fin (V2C8Raw.order g) × Fin (V2C8Raw.order g) :=
  (⟨V2C8Raw.digit g (7+2*e.val)%V2C8Raw.order g,Nat.mod_lt _ (Nat.succ_pos _)⟩,
   ⟨V2C8Raw.digit g (8+2*e.val)%V2C8Raw.order g,Nat.mod_lt _ (Nat.succ_pos _)⟩)

def sourceCheck {m n : Nat} (G : Fin m → Fin n × Fin n) (a : Chart) (d : Nat)
    (rs : List (Nat × Nat)) : Bool :=
  topologyCheck G a && rs.all (fun p => ReserveArithmetic.massOK d p.2) &&
    Walsh.good (a.indices m) d rs && ReserveArithmetic.scoreOK m n d rs

open V2C8Raw

def simpleWide (g c w : Nat) : Bool :=
  let is := List.range (length c)
  let es := is.map (edge c)
  let vs := is.map (vertex c)
  fresh 0 es && fresh 0 vs && (marked es == w) && is.all (fun i =>
    let e := edge c i
    let u := vertex c i
    let v := vertex c ((i+1) % length c)
    let p := ends g e
    e < size g && u < order g && ((p == (u,v)) || (p == (v,u)))) &&
    w < 2^(size g)

def supportCheck (g d : Nat) (rows : List (Nat × Nat)) (codes : List Nat) : Bool :=
  0<d && rows.length==codes.length &&
  (rows.zip codes).all (fun p => simpleWide g p.2 p.1.1) &&
  decide (rows.map Prod.fst).Nodup &&
  (List.range (size g)).all (fun e => (rows.map (fun p => if p.1.testBit e then p.2 else 0)).sum==d)

def SourceWitness (g : Nat) : Prop :=
  ∃ d xs a,V2C8Raw.check g d xs=true ∧ sourceCheck (packedEndpoints g) a d (pairs xs)=true

end DistinctCycleLengths.V2.TwoState.Hull.ReserveRows
