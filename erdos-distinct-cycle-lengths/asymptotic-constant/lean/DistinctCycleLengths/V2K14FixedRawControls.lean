module
public import DistinctCycleLengths.V2K14FixedEvents
public import DistinctCycleLengths.V2K14FixedFineData

/-! Test the maximum of a native quadratic against the original fixed
ceiling for its coarse cell. A binary quadratic on the nonnegative
quadrant is nonnegative exactly when the two diagonal controls are
nonnegative and its negative middle control satisfies the discriminant
bound. This includes an interior maximum without rounding the vertex. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile
open CurrentResidual

def coarseCell (k : Knot) := (320*k.numerator)/k.denominator

def rawControls (x y : Knot) : Int × Int × Int × Int :=
  let d := (x.denominator : Int)*y.denominator
  let l := (x.numerator : Int)*y.denominator
  let h := (y.numerator : Int)*x.denominator
  let a := x.coeff.1*d^2
  let b := x.coeff.2.1*d
  let c := x.coeff.2.2
  (2*d^2, 2*(a+b*l+c*l^2),2*a+b*(l+h)+2*c*l*h,2*(a+b*h+c*h^2))

def rawOK (s : Sweep) (cap : Nat → Nat) (j : Nat) : Bool :=
  let x := s.knot j
  let y := s.knot (j+1)
  let cell := coarseCell x
  let p := rawControls x y
  let level := (cap cell : Int)*p.1
  let a := level - 10*p.2.1
  let b := level - 10*p.2.2.1
  let c := level - 10*p.2.2.2
  decide (0<x.denominator ∧ 0<y.denominator ∧
    x.numerator*y.denominator < y.numerator*x.denominator ∧ cell<15365 ∧
    cell*x.denominator ≤ 320*x.numerator ∧ 320*y.numerator ≤ (cell+1)*y.denominator ∧
    0≤a ∧ 0≤c ∧ (0≤b ∨ b^2≤a*c))

def linked (s : Sweep) (r : Row) (p : FineRow) (j : Nat) : Bool :=
  let x := s.knot j
  let y := s.knot (j+1)
  decide (j+1 < s.knots ∧ x.coeff = (p.constant,p.linear,p.quadratic) ∧
    x.numerator*33323*CurrentResidual.scale ≤ r.lo*50000*x.denominator ∧
    r.hi*50000*y.denominator ≤ y.numerator*33323*CurrentResidual.scale)

end DistinctCycleLengths.V2K14.Ledger.FixedProfile
