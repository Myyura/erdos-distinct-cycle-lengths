module
public import DistinctCycleLengths.CurrentResidualArithmetic
public import DistinctCycleLengths.V2K14MovingOccupationTarget
public meta import DistinctCycleLengths.V2K14MovingOccupationTarget
public import Mathlib.Tactic.Eval

/-! Compare the fixed polynomial from the original row sweep against each
published Bernstein residual. All coefficients here are signed integers. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile
open CurrentResidual

structure FineRow where
  cell : Nat
  load : Nat
  constant : Int
  linear : Int
  quadratic : Int
deriving DecidableEq

abbrev fixedScale : Nat := 10^22
abbrev movingScale : Nat := 10^23
abbrev nativeDen : Int := (CurrentResidual.scale : Int)*33323
abbrev controlDen : Int := 2 * nativeDen^2 * fixedScale

def literalWord : Nat := eval% MovingHistogram.occupation
theorem literal_eq : literalWord = MovingHistogram.occupation := by decide +kernel

def FineRow.controls (p : FineRow) (r : Row) : Int × Int × Int :=
  let l := (r.lo:Int)*50000
  let h := (r.hi:Int)*50000
  let a := p.constant*nativeDen^2
  let b := p.linear*nativeDen
  let c := p.quadratic
  (2*(a+b*l+c*l^2),2*a+b*(l+h)+2*c*l*h,2*(a+b*h+c*h^2))

def controlOK (u z : Nat) (n : Int) : Bool :=
  decide (0 ≤ n ∧ (CurrentResidual.scale:Int)*n + (z + u*(10^7:Nat):Nat)*controlDen ≤
    (CurrentResidual.scale:Int)*controlDen)

def FineRow.good (p : FineRow) (r : Row) : Bool :=
  let k := p.controls r
  decide (p.cell < 15365 ∧ p.cell * 33323 * CurrentResidual.scale ≤ 16000000*r.lo ∧
    16000000*r.hi ≤ (p.cell+1)*33323*CurrentResidual.scale ∧
    p.load = (literalWord >>> (96*p.cell)) % MovingHistogram.radix) &&
  controlOK p.load r.left k.1 && controlOK p.load r.middle k.2.1 && controlOK p.load r.right k.2.2

end DistinctCycleLengths.V2K14.Ledger.FixedProfile
