module
public import DistinctCycleLengths.V2K14FixedSpheres

/-! Native rational grid denominators of the fixed spherical input rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.SphereRow

def ledgerDenominator (r : SphereRow) : ℕ :=
  match r.base.sourceIndex with
  | 904 => 100000000
  | 0 | 1 | 2 | 3 | 4 | 8 | 9 | 10 | 11 | 12 | 13 | 15 | 17 | 18 | 19 | 21 | 22 | 23 | 844 | 861 | 865 => 1000000000
  | 857 => 10000000000
  | 932 | 933 | 934 | 935 | 936 | 937 | 938 | 939 | 940 => 100000000000
  | 799 | 836 => 1000000000000
  | _ => 0

def ledgerPrecision (r : SphereRow) : ℕ := r.ledgerDenominator / r.base.edgeDen

theorem ledger_denominators : sphereRows.all (fun r => decide
    (0 < r.ledgerPrecision ∧ r.ledgerPrecision * r.base.edgeDen = r.ledgerDenominator)) := by decide +kernel

end DistinctCycleLengths.V2K14Fixed.SphereRow
