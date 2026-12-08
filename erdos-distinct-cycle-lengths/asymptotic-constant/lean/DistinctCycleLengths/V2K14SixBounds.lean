module
public import DistinctCycleLengths.V2K14SixShard0
public import DistinctCycleLengths.V2K14SixShard1
public import DistinctCycleLengths.V2K14SixShard2
public import DistinctCycleLengths.V2K14SixShard3

/-! Integer replay of the rounded cell loads of the six-edge K14 rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14
open Certificate

def checkedBands : List Band := bands00 ++ bands01 ++ bands02 ++ bands03 ++ bands04 ++ bands05 ++ bands06 ++ bands07 ++ bands08 ++ bands09 ++ bands10 ++ bands11 ++ bands12 ++ bands13 ++ bands14 ++ bands15 ++ bands16 ++ bands17 ++ bands18 ++ bands19

theorem expand_bands : upperBands rows = checkedBands := by
  have app (xs ys : List SixRow) : upperBands (xs++ys) = upperBands xs ++ upperBands ys :=
    List.flatMap_append
  simp only [rows, group0, group1, group2, group3, app, bands_eq00, bands_eq01, bands_eq02, bands_eq03, bands_eq04, bands_eq05, bands_eq06, bands_eq07, bands_eq08, bands_eq09, bands_eq10, bands_eq11, bands_eq12, bands_eq13, bands_eq14, bands_eq15, bands_eq16, bands_eq17, bands_eq18, bands_eq19, checkedBands, List.append_assoc]

def cellOk (k : ℕ) :=
  let a := 880 + 16*k
  check 4 a (checkedBands.filter (overlaps a (a+16)))

set_option maxRecDepth 8000 in
theorem extent : checkedBands.all (fun b => decide (880 ≤ b.lo ∧ b.hi ≤ 1424)) = true := by decide

end DistinctCycleLengths.V2K14
