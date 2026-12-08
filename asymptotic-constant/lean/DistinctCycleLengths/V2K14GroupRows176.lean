module
public import DistinctCycleLengths.V2K14MovingAffine11
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1408
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1409
public import DistinctCycleLengths.V2K14Shape34
public import DistinctCycleLengths.V2K14GroupEvidence1410
public import DistinctCycleLengths.V2K14GroupEvidence1411
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1412
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1413
public import DistinctCycleLengths.V2K14GroupEvidence1414
public import DistinctCycleLengths.V2K14Shape18
public import DistinctCycleLengths.V2K14GroupEvidence1415
public import DistinctCycleLengths.V2K14Shape06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1408 : RowHistogram (V2K14MovingAffine11.part0[0]) := by
  let r := V2K14MovingAffine11.part0[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1408.groups R1408.strict
  · rw [show r.sourceIndex = 1440 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1408.tape R1408.word (explicit_masks _) R1408.groups
      R1408.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1408.weights by decide +kernel]
        exact R1408.endpoints_ok) (sorted_of_strict _ R1408.strict)

theorem row1409 : RowHistogram (V2K14MovingAffine11.part0[1]) := by
  let r := V2K14MovingAffine11.part0[1]
  let s := Spectra.shape139
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1409.groups R1409.strict
  · rw [show r.sourceIndex = 1441 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1409.tape R1409.word (explicit_masks _) R1409.groups
      R1409.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1409.weights by decide +kernel]
        exact R1409.endpoints_ok) (sorted_of_strict _ R1409.strict)

theorem row1410 : RowHistogram (V2K14MovingAffine11.part0[2]) := by
  let r := V2K14MovingAffine11.part0[2]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1410.groups R1410.strict
  · rw [show r.sourceIndex = 1442 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1410.tape R1410.word (explicit_masks _) R1410.groups
      R1410.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1410.weights by decide +kernel]
        exact R1410.endpoints_ok) (sorted_of_strict _ R1410.strict)

theorem row1411 : RowHistogram (V2K14MovingAffine11.part0[3]) := by
  let r := V2K14MovingAffine11.part0[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1411.groups R1411.strict
  · rw [show r.sourceIndex = 1443 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1411.tape R1411.word (explicit_masks _) R1411.groups
      R1411.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1411.weights by decide +kernel]
        exact R1411.endpoints_ok) (sorted_of_strict _ R1411.strict)

theorem row1412 : RowHistogram (V2K14MovingAffine11.part0[4]) := by
  let r := V2K14MovingAffine11.part0[4]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1412.groups R1412.strict
  · rw [show r.sourceIndex = 1444 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1412.tape R1412.word (explicit_masks _) R1412.groups
      R1412.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1412.weights by decide +kernel]
        exact R1412.endpoints_ok) (sorted_of_strict _ R1412.strict)

theorem row1413 : RowHistogram (V2K14MovingAffine11.part0[5]) := by
  let r := V2K14MovingAffine11.part0[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1413.groups R1413.strict
  · rw [show r.sourceIndex = 1445 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1413.tape R1413.word (explicit_masks _) R1413.groups
      R1413.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1413.weights by decide +kernel]
        exact R1413.endpoints_ok) (sorted_of_strict _ R1413.strict)

theorem row1414 : RowHistogram (V2K14MovingAffine11.part0[6]) := by
  let r := V2K14MovingAffine11.part0[6]
  let s := Spectra.shape73
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1414.groups R1414.strict
  · rw [show r.sourceIndex = 1446 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1414.tape R1414.word (explicit_masks _) R1414.groups
      R1414.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1414.weights by decide +kernel]
        exact R1414.endpoints_ok) (sorted_of_strict _ R1414.strict)

theorem row1415 : RowHistogram (V2K14MovingAffine11.part0[7]) := by
  let r := V2K14MovingAffine11.part0[7]
  let s := Spectra.shape26
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1415.groups R1415.strict
  · rw [show r.sourceIndex = 1447 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1415.tape R1415.word (explicit_masks _) R1415.groups
      R1415.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1415.weights by decide +kernel]
        exact R1415.endpoints_ok) (sorted_of_strict _ R1415.strict)

theorem V2K14GroupRows176_covered : ∀ r ∈ V2K14MovingAffine11.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1408
  · exact row1409
  · exact row1410
  · exact row1411
  · exact row1412
  · exact row1413
  · exact row1414
  · exact row1415

end DistinctCycleLengths.V2K14Moving.GroupChecks
