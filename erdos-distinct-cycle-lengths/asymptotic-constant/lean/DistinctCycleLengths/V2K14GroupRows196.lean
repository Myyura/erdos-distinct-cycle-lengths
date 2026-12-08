module
public import DistinctCycleLengths.V2K14MovingAffine12
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1568
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1569
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1570
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1571
public import DistinctCycleLengths.V2K14GroupEvidence1572
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence1573
public import DistinctCycleLengths.V2K14GroupEvidence1574
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence1575
public import DistinctCycleLengths.V2K14Shape17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1568 : RowHistogram (V2K14MovingAffine12.part4[0]) := by
  let r := V2K14MovingAffine12.part4[0]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1568.groups R1568.strict
  · rw [show r.sourceIndex = 1612 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1568.tape R1568.word (explicit_masks _) R1568.groups
      R1568.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1568.weights by decide +kernel]
        exact R1568.endpoints_ok) (sorted_of_strict _ R1568.strict)

theorem row1569 : RowHistogram (V2K14MovingAffine12.part4[1]) := by
  let r := V2K14MovingAffine12.part4[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1569.groups R1569.strict
  · rw [show r.sourceIndex = 1613 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1569.tape R1569.word (explicit_masks _) R1569.groups
      R1569.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1569.weights by decide +kernel]
        exact R1569.endpoints_ok) (sorted_of_strict _ R1569.strict)

theorem row1570 : RowHistogram (V2K14MovingAffine12.part4[2]) := by
  let r := V2K14MovingAffine12.part4[2]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1570.groups R1570.strict
  · rw [show r.sourceIndex = 1614 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1570.tape R1570.word (explicit_masks _) R1570.groups
      R1570.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1570.weights by decide +kernel]
        exact R1570.endpoints_ok) (sorted_of_strict _ R1570.strict)

theorem row1571 : RowHistogram (V2K14MovingAffine12.part4[3]) := by
  let r := V2K14MovingAffine12.part4[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1571.groups R1571.strict
  · rw [show r.sourceIndex = 1615 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1571.tape R1571.word (explicit_masks _) R1571.groups
      R1571.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1571.weights by decide +kernel]
        exact R1571.endpoints_ok) (sorted_of_strict _ R1571.strict)

theorem row1572 : RowHistogram (V2K14MovingAffine12.part4[4]) := by
  let r := V2K14MovingAffine12.part4[4]
  let s := Spectra.shape5
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1572.groups R1572.strict
  · rw [show r.sourceIndex = 1616 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1572.tape R1572.word (explicit_masks _) R1572.groups
      R1572.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1572.weights by decide +kernel]
        exact R1572.endpoints_ok) (sorted_of_strict _ R1572.strict)

theorem row1573 : RowHistogram (V2K14MovingAffine12.part4[5]) := by
  let r := V2K14MovingAffine12.part4[5]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1573.groups R1573.strict
  · rw [show r.sourceIndex = 1617 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1573.tape R1573.word (explicit_masks _) R1573.groups
      R1573.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1573.weights by decide +kernel]
        exact R1573.endpoints_ok) (sorted_of_strict _ R1573.strict)

theorem row1574 : RowHistogram (V2K14MovingAffine12.part4[6]) := by
  let r := V2K14MovingAffine12.part4[6]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1574.groups R1574.strict
  · rw [show r.sourceIndex = 1618 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1574.tape R1574.word (explicit_masks _) R1574.groups
      R1574.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1574.weights by decide +kernel]
        exact R1574.endpoints_ok) (sorted_of_strict _ R1574.strict)

theorem row1575 : RowHistogram (V2K14MovingAffine12.part4[7]) := by
  let r := V2K14MovingAffine12.part4[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1575.groups R1575.strict
  · rw [show r.sourceIndex = 1619 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1575.tape R1575.word (explicit_masks _) R1575.groups
      R1575.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1575.weights by decide +kernel]
        exact R1575.endpoints_ok) (sorted_of_strict _ R1575.strict)

theorem V2K14GroupRows196_covered : ∀ r ∈ V2K14MovingAffine12.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1568
  · exact row1569
  · exact row1570
  · exact row1571
  · exact row1572
  · exact row1573
  · exact row1574
  · exact row1575

end DistinctCycleLengths.V2K14Moving.GroupChecks
