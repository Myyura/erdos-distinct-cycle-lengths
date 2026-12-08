module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1672
public import DistinctCycleLengths.V2K14MidShape041
public import DistinctCycleLengths.V2K14GroupEvidence1673
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14GroupEvidence1674
public import DistinctCycleLengths.V2K14GroupEvidence1675
public import DistinctCycleLengths.V2K14GroupEvidence1676
public import DistinctCycleLengths.V2K14LargeTape233
public import DistinctCycleLengths.V2K14GroupEvidence1677
public import DistinctCycleLengths.V2K14GroupEvidence1678
public import DistinctCycleLengths.V2K14GroupEvidence1679
public import DistinctCycleLengths.V2K14MidShape010

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1672 : RowHistogram (V2K14MovingAffine13.part1[0]) := by
  let r := V2K14MovingAffine13.part1[0]
  let s := MidSpectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1672.groups R1672.strict
  · rw [show r.sourceIndex = 1716 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R1672.tape R1672.word (explicit_masks _) R1672.groups
      R1672.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1672.weights by decide +kernel]
        exact R1672.endpoints_ok) (sorted_of_strict _ R1672.strict)

theorem row1673 : RowHistogram (V2K14MovingAffine13.part1[1]) := by
  let r := V2K14MovingAffine13.part1[1]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1673.groups R1673.strict
  · rw [show r.sourceIndex = 1717 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1673.tape R1673.word (explicit_masks _) R1673.groups
      R1673.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1673.weights by decide +kernel]
        exact R1673.endpoints_ok) (sorted_of_strict _ R1673.strict)

theorem row1674 : RowHistogram (V2K14MovingAffine13.part1[2]) := by
  let r := V2K14MovingAffine13.part1[2]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1674.groups R1674.strict
  · rw [show r.sourceIndex = 1718 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1674.tape R1674.word (explicit_masks _) R1674.groups
      R1674.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1674.weights by decide +kernel]
        exact R1674.endpoints_ok) (sorted_of_strict _ R1674.strict)

theorem row1675 : RowHistogram (V2K14MovingAffine13.part1[3]) := by
  let r := V2K14MovingAffine13.part1[3]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1675.groups R1675.strict
  · rw [show r.sourceIndex = 1719 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1675.tape R1675.word (explicit_masks _) R1675.groups
      R1675.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1675.weights by decide +kernel]
        exact R1675.endpoints_ok) (sorted_of_strict _ R1675.strict)

theorem row1676 : RowHistogram (V2K14MovingAffine13.part1[4]) := by
  let r := V2K14MovingAffine13.part1[4]
  let s := (LargeSpectra.data233.complete LargeSpectra.valid233 LargeSpectra.unique233)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1676.groups R1676.strict
  · rw [show r.sourceIndex = 1720 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1676.tape R1676.word (canonical_masks LargeSpectra.data233 LargeSpectra.valid233 LargeSpectra.unique233 LargeSpectra.Tape233.bits LargeSpectra.Tape233.valid) R1676.groups
      R1676.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1676.weights by decide +kernel]
        exact R1676.endpoints_ok) (sorted_of_strict _ R1676.strict)

theorem row1677 : RowHistogram (V2K14MovingAffine13.part1[5]) := by
  let r := V2K14MovingAffine13.part1[5]
  let s := (LargeSpectra.data233.complete LargeSpectra.valid233 LargeSpectra.unique233)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1677.groups R1677.strict
  · rw [show r.sourceIndex = 1721 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1677.tape R1677.word (canonical_masks LargeSpectra.data233 LargeSpectra.valid233 LargeSpectra.unique233 LargeSpectra.Tape233.bits LargeSpectra.Tape233.valid) R1677.groups
      R1677.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1677.weights by decide +kernel]
        exact R1677.endpoints_ok) (sorted_of_strict _ R1677.strict)

theorem row1678 : RowHistogram (V2K14MovingAffine13.part1[6]) := by
  let r := V2K14MovingAffine13.part1[6]
  let s := (LargeSpectra.data233.complete LargeSpectra.valid233 LargeSpectra.unique233)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1678.groups R1678.strict
  · rw [show r.sourceIndex = 1722 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1678.tape R1678.word (canonical_masks LargeSpectra.data233 LargeSpectra.valid233 LargeSpectra.unique233 LargeSpectra.Tape233.bits LargeSpectra.Tape233.valid) R1678.groups
      R1678.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1678.weights by decide +kernel]
        exact R1678.endpoints_ok) (sorted_of_strict _ R1678.strict)

theorem row1679 : RowHistogram (V2K14MovingAffine13.part1[7]) := by
  let r := V2K14MovingAffine13.part1[7]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1679.groups R1679.strict
  · rw [show r.sourceIndex = 1723 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1679.tape R1679.word (explicit_masks _) R1679.groups
      R1679.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1679.weights by decide +kernel]
        exact R1679.endpoints_ok) (sorted_of_strict _ R1679.strict)

theorem V2K14GroupRows209_covered : ∀ r ∈ V2K14MovingAffine13.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1672
  · exact row1673
  · exact row1674
  · exact row1675
  · exact row1676
  · exact row1677
  · exact row1678
  · exact row1679

end DistinctCycleLengths.V2K14Moving.GroupChecks
