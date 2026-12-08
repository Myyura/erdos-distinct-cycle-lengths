module
public import DistinctCycleLengths.V2K14MovingAffine11
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1432
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence1433
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1434
public import DistinctCycleLengths.V2K14GroupEvidence1435
public import DistinctCycleLengths.V2K14GroupEvidence1436
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1437
public import DistinctCycleLengths.V2K14GroupEvidence1438
public import DistinctCycleLengths.V2K14GroupEvidence1439

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1432 : RowHistogram (V2K14MovingAffine11.part3[0]) := by
  let r := V2K14MovingAffine11.part3[0]
  let s := Spectra.shape4
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1432.groups R1432.strict
  · rw [show r.sourceIndex = 1464 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1432.tape R1432.word (explicit_masks _) R1432.groups
      R1432.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1432.weights by decide +kernel]
        exact R1432.endpoints_ok) (sorted_of_strict _ R1432.strict)

theorem row1433 : RowHistogram (V2K14MovingAffine11.part3[1]) := by
  let r := V2K14MovingAffine11.part3[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1433.groups R1433.strict
  · rw [show r.sourceIndex = 1465 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1433.tape R1433.word (explicit_masks _) R1433.groups
      R1433.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1433.weights by decide +kernel]
        exact R1433.endpoints_ok) (sorted_of_strict _ R1433.strict)

theorem row1434 : RowHistogram (V2K14MovingAffine11.part3[2]) := by
  let r := V2K14MovingAffine11.part3[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1434.groups R1434.strict
  · rw [show r.sourceIndex = 1466 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1434.tape R1434.word (explicit_masks _) R1434.groups
      R1434.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1434.weights by decide +kernel]
        exact R1434.endpoints_ok) (sorted_of_strict _ R1434.strict)

theorem row1435 : RowHistogram (V2K14MovingAffine11.part3[3]) := by
  let r := V2K14MovingAffine11.part3[3]
  let s := Spectra.shape4
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1435.groups R1435.strict
  · rw [show r.sourceIndex = 1467 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1435.tape R1435.word (explicit_masks _) R1435.groups
      R1435.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1435.weights by decide +kernel]
        exact R1435.endpoints_ok) (sorted_of_strict _ R1435.strict)

theorem row1436 : RowHistogram (V2K14MovingAffine11.part3[4]) := by
  let r := V2K14MovingAffine11.part3[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1436.groups R1436.strict
  · rw [show r.sourceIndex = 1468 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1436.tape R1436.word (explicit_masks _) R1436.groups
      R1436.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1436.weights by decide +kernel]
        exact R1436.endpoints_ok) (sorted_of_strict _ R1436.strict)

theorem row1437 : RowHistogram (V2K14MovingAffine11.part3[5]) := by
  let r := V2K14MovingAffine11.part3[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1437.groups R1437.strict
  · rw [show r.sourceIndex = 1469 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1437.tape R1437.word (explicit_masks _) R1437.groups
      R1437.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1437.weights by decide +kernel]
        exact R1437.endpoints_ok) (sorted_of_strict _ R1437.strict)

theorem row1438 : RowHistogram (V2K14MovingAffine11.part3[6]) := by
  let r := V2K14MovingAffine11.part3[6]
  let s := Spectra.shape4
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1438.groups R1438.strict
  · rw [show r.sourceIndex = 1470 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1438.tape R1438.word (explicit_masks _) R1438.groups
      R1438.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1438.weights by decide +kernel]
        exact R1438.endpoints_ok) (sorted_of_strict _ R1438.strict)

theorem row1439 : RowHistogram (V2K14MovingAffine11.part3[7]) := by
  let r := V2K14MovingAffine11.part3[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1439.groups R1439.strict
  · rw [show r.sourceIndex = 1471 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1439.tape R1439.word (explicit_masks _) R1439.groups
      R1439.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1439.weights by decide +kernel]
        exact R1439.endpoints_ok) (sorted_of_strict _ R1439.strict)

theorem V2K14GroupRows179_covered : ∀ r ∈ V2K14MovingAffine11.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1432
  · exact row1433
  · exact row1434
  · exact row1435
  · exact row1436
  · exact row1437
  · exact row1438
  · exact row1439

end DistinctCycleLengths.V2K14Moving.GroupChecks
