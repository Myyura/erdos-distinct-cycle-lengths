module
public import DistinctCycleLengths.V2K14MovingAffine11
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1448
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1449
public import DistinctCycleLengths.V2K14GroupEvidence1450
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1451
public import DistinctCycleLengths.V2K14GroupEvidence1452
public import DistinctCycleLengths.V2K14GroupEvidence1453
public import DistinctCycleLengths.V2K14GroupEvidence1454
public import DistinctCycleLengths.V2K14Shape16
public import DistinctCycleLengths.V2K14GroupEvidence1455
public import DistinctCycleLengths.V2K14Shape20

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1448 : RowHistogram (V2K14MovingAffine11.part5[0]) := by
  let r := V2K14MovingAffine11.part5[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1448.groups R1448.strict
  · rw [show r.sourceIndex = 1480 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1448.tape R1448.word (explicit_masks _) R1448.groups
      R1448.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1448.weights by decide +kernel]
        exact R1448.endpoints_ok) (sorted_of_strict _ R1448.strict)

theorem row1449 : RowHistogram (V2K14MovingAffine11.part5[1]) := by
  let r := V2K14MovingAffine11.part5[1]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1449.groups R1449.strict
  · rw [show r.sourceIndex = 1481 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1449.tape R1449.word (explicit_masks _) R1449.groups
      R1449.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1449.weights by decide +kernel]
        exact R1449.endpoints_ok) (sorted_of_strict _ R1449.strict)

theorem row1450 : RowHistogram (V2K14MovingAffine11.part5[2]) := by
  let r := V2K14MovingAffine11.part5[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1450.groups R1450.strict
  · rw [show r.sourceIndex = 1482 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1450.tape R1450.word (explicit_masks _) R1450.groups
      R1450.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1450.weights by decide +kernel]
        exact R1450.endpoints_ok) (sorted_of_strict _ R1450.strict)

theorem row1451 : RowHistogram (V2K14MovingAffine11.part5[3]) := by
  let r := V2K14MovingAffine11.part5[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1451.groups R1451.strict
  · rw [show r.sourceIndex = 1483 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1451.tape R1451.word (explicit_masks _) R1451.groups
      R1451.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1451.weights by decide +kernel]
        exact R1451.endpoints_ok) (sorted_of_strict _ R1451.strict)

theorem row1452 : RowHistogram (V2K14MovingAffine11.part5[4]) := by
  let r := V2K14MovingAffine11.part5[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1452.groups R1452.strict
  · rw [show r.sourceIndex = 1484 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1452.tape R1452.word (explicit_masks _) R1452.groups
      R1452.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1452.weights by decide +kernel]
        exact R1452.endpoints_ok) (sorted_of_strict _ R1452.strict)

theorem row1453 : RowHistogram (V2K14MovingAffine11.part5[5]) := by
  let r := V2K14MovingAffine11.part5[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1453.groups R1453.strict
  · rw [show r.sourceIndex = 1485 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1453.tape R1453.word (explicit_masks _) R1453.groups
      R1453.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1453.weights by decide +kernel]
        exact R1453.endpoints_ok) (sorted_of_strict _ R1453.strict)

theorem row1454 : RowHistogram (V2K14MovingAffine11.part5[6]) := by
  let r := V2K14MovingAffine11.part5[6]
  let s := Spectra.shape66
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1454.groups R1454.strict
  · rw [show r.sourceIndex = 1486 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1454.tape R1454.word (explicit_masks _) R1454.groups
      R1454.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1454.weights by decide +kernel]
        exact R1454.endpoints_ok) (sorted_of_strict _ R1454.strict)

theorem row1455 : RowHistogram (V2K14MovingAffine11.part5[7]) := by
  let r := V2K14MovingAffine11.part5[7]
  let s := Spectra.shape83
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1455.groups R1455.strict
  · rw [show r.sourceIndex = 1487 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1455.tape R1455.word (explicit_masks _) R1455.groups
      R1455.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1455.weights by decide +kernel]
        exact R1455.endpoints_ok) (sorted_of_strict _ R1455.strict)

theorem V2K14GroupRows181_covered : ∀ r ∈ V2K14MovingAffine11.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1448
  · exact row1449
  · exact row1450
  · exact row1451
  · exact row1452
  · exact row1453
  · exact row1454
  · exact row1455

end DistinctCycleLengths.V2K14Moving.GroupChecks
