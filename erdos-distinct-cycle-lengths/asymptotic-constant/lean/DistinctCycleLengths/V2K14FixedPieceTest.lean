module
public import DistinctCycleLengths.V2K14FixedRawControls

/-! Source intervals may extend across several coarse cells. Check the
sign of their own rounded polynomial on the full original interval. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile

def pieceOK (s : Sweep) (i : Nat) : Bool :=
  let p := s.source i
  let x := s.knot p.lo
  let y := s.knot p.hi
  let q := rawControls {x with coeff := p.coeff} y
  decide (p.row < 969 ∧ p.hi < s.knots ∧
    ((0≤p.coeff.1 ∧ 0≤p.coeff.2.1 ∧ 0≤p.coeff.2.2) ∨
      (0≤q.2.1 ∧ 0≤q.2.2.2 ∧ (0≤q.2.2.1 ∨ q.2.2.1^2 ≤ q.2.1*q.2.2.2))))

end DistinctCycleLengths.V2K14.Ledger.FixedProfile
