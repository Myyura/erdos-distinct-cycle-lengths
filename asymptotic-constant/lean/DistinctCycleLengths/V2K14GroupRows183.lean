module
public import DistinctCycleLengths.V2K14MovingAffine11
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1464
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1465
public import DistinctCycleLengths.V2K14Shape15
public import DistinctCycleLengths.V2K14GroupEvidence1466
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1467
public import DistinctCycleLengths.V2K14Shape06
public import DistinctCycleLengths.V2K14GroupEvidence1468
public import DistinctCycleLengths.V2K14GroupEvidence1469
public import DistinctCycleLengths.V2K14GroupEvidence1470
public import DistinctCycleLengths.V2K14GroupEvidence1471

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1464 : RowHistogram (V2K14MovingAffine11.part7[0]) := by
  let r := V2K14MovingAffine11.part7[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1464.groups R1464.strict
  · rw [show r.sourceIndex = 1496 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1464.tape R1464.word (explicit_masks _) R1464.groups
      R1464.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1464.weights by decide +kernel]
        exact R1464.endpoints_ok) (sorted_of_strict _ R1464.strict)

theorem row1465 : RowHistogram (V2K14MovingAffine11.part7[1]) := by
  let r := V2K14MovingAffine11.part7[1]
  let s := Spectra.shape63
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1465.groups R1465.strict
  · rw [show r.sourceIndex = 1497 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1465.tape R1465.word (explicit_masks _) R1465.groups
      R1465.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1465.weights by decide +kernel]
        exact R1465.endpoints_ok) (sorted_of_strict _ R1465.strict)

theorem row1466 : RowHistogram (V2K14MovingAffine11.part7[2]) := by
  let r := V2K14MovingAffine11.part7[2]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1466.groups R1466.strict
  · rw [show r.sourceIndex = 1498 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1466.tape R1466.word (explicit_masks _) R1466.groups
      R1466.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1466.weights by decide +kernel]
        exact R1466.endpoints_ok) (sorted_of_strict _ R1466.strict)

theorem row1467 : RowHistogram (V2K14MovingAffine11.part7[3]) := by
  let r := V2K14MovingAffine11.part7[3]
  let s := Spectra.shape26
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1467.groups R1467.strict
  · rw [show r.sourceIndex = 1499 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1467.tape R1467.word (explicit_masks _) R1467.groups
      R1467.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1467.weights by decide +kernel]
        exact R1467.endpoints_ok) (sorted_of_strict _ R1467.strict)

theorem row1468 : RowHistogram (V2K14MovingAffine11.part7[4]) := by
  let r := V2K14MovingAffine11.part7[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1468.groups R1468.strict
  · rw [show r.sourceIndex = 1500 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1468.tape R1468.word (explicit_masks _) R1468.groups
      R1468.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1468.weights by decide +kernel]
        exact R1468.endpoints_ok) (sorted_of_strict _ R1468.strict)

theorem row1469 : RowHistogram (V2K14MovingAffine11.part7[5]) := by
  let r := V2K14MovingAffine11.part7[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1469.groups R1469.strict
  · rw [show r.sourceIndex = 1501 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1469.tape R1469.word (explicit_masks _) R1469.groups
      R1469.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1469.weights by decide +kernel]
        exact R1469.endpoints_ok) (sorted_of_strict _ R1469.strict)

theorem row1470 : RowHistogram (V2K14MovingAffine11.part7[6]) := by
  let r := V2K14MovingAffine11.part7[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1470.groups R1470.strict
  · rw [show r.sourceIndex = 1502 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1470.tape R1470.word (explicit_masks _) R1470.groups
      R1470.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1470.weights by decide +kernel]
        exact R1470.endpoints_ok) (sorted_of_strict _ R1470.strict)

theorem row1471 : RowHistogram (V2K14MovingAffine11.part7[7]) := by
  let r := V2K14MovingAffine11.part7[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1471.groups R1471.strict
  · rw [show r.sourceIndex = 1503 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1471.tape R1471.word (explicit_masks _) R1471.groups
      R1471.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1471.weights by decide +kernel]
        exact R1471.endpoints_ok) (sorted_of_strict _ R1471.strict)

theorem V2K14GroupRows183_covered : ∀ r ∈ V2K14MovingAffine11.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1464
  · exact row1465
  · exact row1466
  · exact row1467
  · exact row1468
  · exact row1469
  · exact row1470
  · exact row1471

end DistinctCycleLengths.V2K14Moving.GroupChecks
