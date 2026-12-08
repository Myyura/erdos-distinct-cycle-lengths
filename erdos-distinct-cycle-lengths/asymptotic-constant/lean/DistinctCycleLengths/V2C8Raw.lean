module
public import DistinctCycleLengths.V2C8RawKnots
public import Init.Data.List.OfFn
public import Init.Data.List.Nat.Range
public import Init.Data.Nat.Bitwise.Basic

/-! Integer checks for the diagonal C8 catalogue. A cyclic list records one
vertex and the edge starting there at each step. -/
@[expose] public section
namespace DistinctCycleLengths.V2C8Raw

def digit (g j : Nat) := (g >>> (4*j)) % 16
def order (g : Nat) := digit g 4 + 1
def size (g : Nat) := 16 * digit g 5 + digit g 6
def ends (g e : Nat) := (digit g (7+2*e) % order g,digit g (8+2*e) % order g)

def mask (c : Nat) := c &&& 2097151
def weight (c : Nat) := (c >>> 21) &&& 1099511627775
def band (c : Nat) := ((c >>> 61) &&& 127) % 98
def height (c : Nat) := (c >>> 68) &&& 34359738367
def length (c : Nat) := 1 + ((c >>> 107) &&& 15)
def edge (c i : Nat) := (c >>> (111+9*i)) &&& 31
def vertex (c i : Nat) := (c >>> (116+9*i)) &&& 15

def marked : List Nat → Nat
  | [] => 0
  | u::us => (1 <<< u) ||| marked us

def fresh (seen : Nat) : List Nat → Bool
  | [] => true
  | a::xs => !(seen.testBit a) && fresh (seen ||| (1 <<< a)) xs

def simple (g c : Nat) : Bool :=
  let is := List.range (length c)
  let es := is.map (edge c)
  let vs := is.map (vertex c)
  fresh 0 es && fresh 0 vs && (marked es == mask c) && is.all (fun i =>
    let e := edge c i
    let u := vertex c i
    let v := vertex c ((i+1) % length c)
    let p := ends g e
    e < size g && u < order g && ((p == (u,v)) || (p == (v,u)))) &&
    mask c < 2^(size g)

def amount (d c : Nat) : Bool :=
  let j := band c
  let (a,h) := knotAt j
  let (b,k) := knotAt (j+1)
  let z := weight c * xScale
  let l := d*a
  let r := d*b
  a<b && l≤z && z≤r &&
    height c * (d*(b-a)) ≤ h*(r-z)+k*(z-l)

def ordered (prev : Nat) : List Nat → Bool
  | [] => true
  | q::qs => prev < mask q && ordered (mask q) qs

def total (f : Nat → Nat) (xs : List Nat) : Nat := (xs.map f).sum

def check (g d : Nat) (xs : List Nat) : Bool :=
  0 < d && ordered 0 xs && xs.all (fun c => simple g c && amount d c) &&
  (List.range (size g)).all (fun e =>
    total (fun c => if (mask c).testBit e then weight c else 0) xs == d) &&
  2*(size g+1)*hScale ≤ total height xs + 2*order g*hScale

end DistinctCycleLengths.V2C8Raw
