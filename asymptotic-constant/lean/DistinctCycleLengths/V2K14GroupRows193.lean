module
public import DistinctCycleLengths.V2K14MovingAffine12
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1544
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1545
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence1546
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1547
public import DistinctCycleLengths.V2K14GroupEvidence1548
public import DistinctCycleLengths.V2K14GroupEvidence1549
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1550
public import DistinctCycleLengths.V2K14GroupEvidence1551

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1544 : RowHistogram (V2K14MovingAffine12.part1[0]) := by
  let r := V2K14MovingAffine12.part1[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1544.groups R1544.strict
  · rw [show r.sourceIndex = 1588 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1544.tape R1544.word (explicit_masks _) R1544.groups
      R1544.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1544.weights by decide +kernel]
        exact R1544.endpoints_ok) (sorted_of_strict _ R1544.strict)

theorem row1545 : RowHistogram (V2K14MovingAffine12.part1[1]) := by
  let r := V2K14MovingAffine12.part1[1]
  let s := Spectra.shape4
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1545.groups R1545.strict
  · rw [show r.sourceIndex = 1589 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1545.tape R1545.word (explicit_masks _) R1545.groups
      R1545.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1545.weights by decide +kernel]
        exact R1545.endpoints_ok) (sorted_of_strict _ R1545.strict)

theorem row1546 : RowHistogram (V2K14MovingAffine12.part1[2]) := by
  let r := V2K14MovingAffine12.part1[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1546.groups R1546.strict
  · rw [show r.sourceIndex = 1590 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1546.tape R1546.word (explicit_masks _) R1546.groups
      R1546.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1546.weights by decide +kernel]
        exact R1546.endpoints_ok) (sorted_of_strict _ R1546.strict)

theorem row1547 : RowHistogram (V2K14MovingAffine12.part1[3]) := by
  let r := V2K14MovingAffine12.part1[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1547.groups R1547.strict
  · rw [show r.sourceIndex = 1591 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1547.tape R1547.word (explicit_masks _) R1547.groups
      R1547.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1547.weights by decide +kernel]
        exact R1547.endpoints_ok) (sorted_of_strict _ R1547.strict)

theorem row1548 : RowHistogram (V2K14MovingAffine12.part1[4]) := by
  let r := V2K14MovingAffine12.part1[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1548.groups R1548.strict
  · rw [show r.sourceIndex = 1592 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1548.tape R1548.word (explicit_masks _) R1548.groups
      R1548.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1548.weights by decide +kernel]
        exact R1548.endpoints_ok) (sorted_of_strict _ R1548.strict)

theorem row1549 : RowHistogram (V2K14MovingAffine12.part1[5]) := by
  let r := V2K14MovingAffine12.part1[5]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1549.groups R1549.strict
  · rw [show r.sourceIndex = 1593 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1549.tape R1549.word (explicit_masks _) R1549.groups
      R1549.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1549.weights by decide +kernel]
        exact R1549.endpoints_ok) (sorted_of_strict _ R1549.strict)

theorem row1550 : RowHistogram (V2K14MovingAffine12.part1[6]) := by
  let r := V2K14MovingAffine12.part1[6]
  let s := Spectra.shape4
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1550.groups R1550.strict
  · rw [show r.sourceIndex = 1594 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1550.tape R1550.word (explicit_masks _) R1550.groups
      R1550.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1550.weights by decide +kernel]
        exact R1550.endpoints_ok) (sorted_of_strict _ R1550.strict)

theorem row1551 : RowHistogram (V2K14MovingAffine12.part1[7]) := by
  let r := V2K14MovingAffine12.part1[7]
  let s := Spectra.shape4
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1551.groups R1551.strict
  · rw [show r.sourceIndex = 1595 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1551.tape R1551.word (explicit_masks _) R1551.groups
      R1551.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1551.weights by decide +kernel]
        exact R1551.endpoints_ok) (sorted_of_strict _ R1551.strict)

theorem V2K14GroupRows193_covered : ∀ r ∈ V2K14MovingAffine12.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1544
  · exact row1545
  · exact row1546
  · exact row1547
  · exact row1548
  · exact row1549
  · exact row1550
  · exact row1551

end DistinctCycleLengths.V2K14Moving.GroupChecks
