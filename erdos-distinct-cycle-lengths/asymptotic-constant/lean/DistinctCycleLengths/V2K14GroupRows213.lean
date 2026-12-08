module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1704
public import DistinctCycleLengths.V2K14MidShape041
public import DistinctCycleLengths.V2K14GroupEvidence1705
public import DistinctCycleLengths.V2K14LargeTape028
public import DistinctCycleLengths.V2K14GroupEvidence1706
public import DistinctCycleLengths.V2K14GroupEvidence1707
public import DistinctCycleLengths.V2K14MidShape024
public import DistinctCycleLengths.V2K14GroupEvidence1708
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence1709
public import DistinctCycleLengths.V2K14GroupEvidence1710
public import DistinctCycleLengths.V2K14GroupEvidence1711
public import DistinctCycleLengths.V2K14LargeTape079

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1704 : RowHistogram (V2K14MovingAffine13.part5[0]) := by
  let r := V2K14MovingAffine13.part5[0]
  let s := MidSpectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1704.groups R1704.strict
  · rw [show r.sourceIndex = 1748 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R1704.tape R1704.word (explicit_masks _) R1704.groups
      R1704.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1704.weights by decide +kernel]
        exact R1704.endpoints_ok) (sorted_of_strict _ R1704.strict)

theorem row1705 : RowHistogram (V2K14MovingAffine13.part5[1]) := by
  let r := V2K14MovingAffine13.part5[1]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1705.groups R1705.strict
  · rw [show r.sourceIndex = 1749 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1705.tape R1705.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R1705.groups
      R1705.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1705.weights by decide +kernel]
        exact R1705.endpoints_ok) (sorted_of_strict _ R1705.strict)

theorem row1706 : RowHistogram (V2K14MovingAffine13.part5[2]) := by
  let r := V2K14MovingAffine13.part5[2]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1706.groups R1706.strict
  · rw [show r.sourceIndex = 1750 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1706.tape R1706.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R1706.groups
      R1706.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1706.weights by decide +kernel]
        exact R1706.endpoints_ok) (sorted_of_strict _ R1706.strict)

theorem row1707 : RowHistogram (V2K14MovingAffine13.part5[3]) := by
  let r := V2K14MovingAffine13.part5[3]
  let s := MidSpectra.shape24
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1707.groups R1707.strict
  · rw [show r.sourceIndex = 1751 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 95 R1707.tape R1707.word (explicit_masks _) R1707.groups
      R1707.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1707.weights by decide +kernel]
        exact R1707.endpoints_ok) (sorted_of_strict _ R1707.strict)

theorem row1708 : RowHistogram (V2K14MovingAffine13.part5[4]) := by
  let r := V2K14MovingAffine13.part5[4]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1708.groups R1708.strict
  · rw [show r.sourceIndex = 1752 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1708.tape R1708.word (explicit_masks _) R1708.groups
      R1708.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1708.weights by decide +kernel]
        exact R1708.endpoints_ok) (sorted_of_strict _ R1708.strict)

theorem row1709 : RowHistogram (V2K14MovingAffine13.part5[5]) := by
  let r := V2K14MovingAffine13.part5[5]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1709.groups R1709.strict
  · rw [show r.sourceIndex = 1753 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1709.tape R1709.word (explicit_masks _) R1709.groups
      R1709.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1709.weights by decide +kernel]
        exact R1709.endpoints_ok) (sorted_of_strict _ R1709.strict)

theorem row1710 : RowHistogram (V2K14MovingAffine13.part5[6]) := by
  let r := V2K14MovingAffine13.part5[6]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1710.groups R1710.strict
  · rw [show r.sourceIndex = 1754 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1710.tape R1710.word (explicit_masks _) R1710.groups
      R1710.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1710.weights by decide +kernel]
        exact R1710.endpoints_ok) (sorted_of_strict _ R1710.strict)

theorem row1711 : RowHistogram (V2K14MovingAffine13.part5[7]) := by
  let r := V2K14MovingAffine13.part5[7]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1711.groups R1711.strict
  · rw [show r.sourceIndex = 1755 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1711.tape R1711.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1711.groups
      R1711.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1711.weights by decide +kernel]
        exact R1711.endpoints_ok) (sorted_of_strict _ R1711.strict)

theorem V2K14GroupRows213_covered : ∀ r ∈ V2K14MovingAffine13.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1704
  · exact row1705
  · exact row1706
  · exact row1707
  · exact row1708
  · exact row1709
  · exact row1710
  · exact row1711

end DistinctCycleLengths.V2K14Moving.GroupChecks
