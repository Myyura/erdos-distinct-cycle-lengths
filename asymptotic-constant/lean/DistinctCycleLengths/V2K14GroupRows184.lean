module
public import DistinctCycleLengths.V2K14MovingAffine11
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1472
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1473
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1474
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1475
public import DistinctCycleLengths.V2K14GroupEvidence1476
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence1477
public import DistinctCycleLengths.V2K14GroupEvidence1478
public import DistinctCycleLengths.V2K14GroupEvidence1479
public import DistinctCycleLengths.V2K14Shape26

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1472 : RowHistogram (V2K14MovingAffine11.part8[0]) := by
  let r := V2K14MovingAffine11.part8[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1472.groups R1472.strict
  · rw [show r.sourceIndex = 1504 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1472.tape R1472.word (explicit_masks _) R1472.groups
      R1472.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1472.weights by decide +kernel]
        exact R1472.endpoints_ok) (sorted_of_strict _ R1472.strict)

theorem row1473 : RowHistogram (V2K14MovingAffine11.part8[1]) := by
  let r := V2K14MovingAffine11.part8[1]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1473.groups R1473.strict
  · rw [show r.sourceIndex = 1505 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1473.tape R1473.word (explicit_masks _) R1473.groups
      R1473.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1473.weights by decide +kernel]
        exact R1473.endpoints_ok) (sorted_of_strict _ R1473.strict)

theorem row1474 : RowHistogram (V2K14MovingAffine11.part8[2]) := by
  let r := V2K14MovingAffine11.part8[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1474.groups R1474.strict
  · rw [show r.sourceIndex = 1506 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1474.tape R1474.word (explicit_masks _) R1474.groups
      R1474.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1474.weights by decide +kernel]
        exact R1474.endpoints_ok) (sorted_of_strict _ R1474.strict)

theorem row1475 : RowHistogram (V2K14MovingAffine11.part8[3]) := by
  let r := V2K14MovingAffine11.part8[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1475.groups R1475.strict
  · rw [show r.sourceIndex = 1507 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1475.tape R1475.word (explicit_masks _) R1475.groups
      R1475.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1475.weights by decide +kernel]
        exact R1475.endpoints_ok) (sorted_of_strict _ R1475.strict)

theorem row1476 : RowHistogram (V2K14MovingAffine11.part8[4]) := by
  let r := V2K14MovingAffine11.part8[4]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1476.groups R1476.strict
  · rw [show r.sourceIndex = 1508 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1476.tape R1476.word (explicit_masks _) R1476.groups
      R1476.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1476.weights by decide +kernel]
        exact R1476.endpoints_ok) (sorted_of_strict _ R1476.strict)

theorem row1477 : RowHistogram (V2K14MovingAffine11.part8[5]) := by
  let r := V2K14MovingAffine11.part8[5]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1477.groups R1477.strict
  · rw [show r.sourceIndex = 1509 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1477.tape R1477.word (explicit_masks _) R1477.groups
      R1477.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1477.weights by decide +kernel]
        exact R1477.endpoints_ok) (sorted_of_strict _ R1477.strict)

theorem row1478 : RowHistogram (V2K14MovingAffine11.part8[6]) := by
  let r := V2K14MovingAffine11.part8[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1478.groups R1478.strict
  · rw [show r.sourceIndex = 1510 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1478.tape R1478.word (explicit_masks _) R1478.groups
      R1478.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1478.weights by decide +kernel]
        exact R1478.endpoints_ok) (sorted_of_strict _ R1478.strict)

theorem row1479 : RowHistogram (V2K14MovingAffine11.part8[7]) := by
  let r := V2K14MovingAffine11.part8[7]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1479.groups R1479.strict
  · rw [show r.sourceIndex = 1511 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1479.tape R1479.word (explicit_masks _) R1479.groups
      R1479.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1479.weights by decide +kernel]
        exact R1479.endpoints_ok) (sorted_of_strict _ R1479.strict)

theorem V2K14GroupRows184_covered : ∀ r ∈ V2K14MovingAffine11.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1472
  · exact row1473
  · exact row1474
  · exact row1475
  · exact row1476
  · exact row1477
  · exact row1478
  · exact row1479

end DistinctCycleLengths.V2K14Moving.GroupChecks
