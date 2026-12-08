module
public import DistinctCycleLengths.V2K14MovingAffine11
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1480
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1481
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence1482
public import DistinctCycleLengths.V2K14GroupEvidence1483
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1484
public import DistinctCycleLengths.V2K14GroupEvidence1485
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1486
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence1487
public import DistinctCycleLengths.V2K14Shape26

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1480 : RowHistogram (V2K14MovingAffine11.part9[0]) := by
  let r := V2K14MovingAffine11.part9[0]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1480.groups R1480.strict
  · rw [show r.sourceIndex = 1512 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1480.tape R1480.word (explicit_masks _) R1480.groups
      R1480.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1480.weights by decide +kernel]
        exact R1480.endpoints_ok) (sorted_of_strict _ R1480.strict)

theorem row1481 : RowHistogram (V2K14MovingAffine11.part9[1]) := by
  let r := V2K14MovingAffine11.part9[1]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1481.groups R1481.strict
  · rw [show r.sourceIndex = 1513 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1481.tape R1481.word (explicit_masks _) R1481.groups
      R1481.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1481.weights by decide +kernel]
        exact R1481.endpoints_ok) (sorted_of_strict _ R1481.strict)

theorem row1482 : RowHistogram (V2K14MovingAffine11.part9[2]) := by
  let r := V2K14MovingAffine11.part9[2]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1482.groups R1482.strict
  · rw [show r.sourceIndex = 1514 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1482.tape R1482.word (explicit_masks _) R1482.groups
      R1482.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1482.weights by decide +kernel]
        exact R1482.endpoints_ok) (sorted_of_strict _ R1482.strict)

theorem row1483 : RowHistogram (V2K14MovingAffine11.part9[3]) := by
  let r := V2K14MovingAffine11.part9[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1483.groups R1483.strict
  · rw [show r.sourceIndex = 1515 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1483.tape R1483.word (explicit_masks _) R1483.groups
      R1483.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1483.weights by decide +kernel]
        exact R1483.endpoints_ok) (sorted_of_strict _ R1483.strict)

theorem row1484 : RowHistogram (V2K14MovingAffine11.part9[4]) := by
  let r := V2K14MovingAffine11.part9[4]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1484.groups R1484.strict
  · rw [show r.sourceIndex = 1516 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1484.tape R1484.word (explicit_masks _) R1484.groups
      R1484.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1484.weights by decide +kernel]
        exact R1484.endpoints_ok) (sorted_of_strict _ R1484.strict)

theorem row1485 : RowHistogram (V2K14MovingAffine11.part9[5]) := by
  let r := V2K14MovingAffine11.part9[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1485.groups R1485.strict
  · rw [show r.sourceIndex = 1517 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1485.tape R1485.word (explicit_masks _) R1485.groups
      R1485.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1485.weights by decide +kernel]
        exact R1485.endpoints_ok) (sorted_of_strict _ R1485.strict)

theorem row1486 : RowHistogram (V2K14MovingAffine11.part9[6]) := by
  let r := V2K14MovingAffine11.part9[6]
  let s := Spectra.shape4
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1486.groups R1486.strict
  · rw [show r.sourceIndex = 1518 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1486.tape R1486.word (explicit_masks _) R1486.groups
      R1486.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1486.weights by decide +kernel]
        exact R1486.endpoints_ok) (sorted_of_strict _ R1486.strict)

theorem row1487 : RowHistogram (V2K14MovingAffine11.part9[7]) := by
  let r := V2K14MovingAffine11.part9[7]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1487.groups R1487.strict
  · rw [show r.sourceIndex = 1519 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1487.tape R1487.word (explicit_masks _) R1487.groups
      R1487.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1487.weights by decide +kernel]
        exact R1487.endpoints_ok) (sorted_of_strict _ R1487.strict)

theorem V2K14GroupRows185_covered : ∀ r ∈ V2K14MovingAffine11.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1480
  · exact row1481
  · exact row1482
  · exact row1483
  · exact row1484
  · exact row1485
  · exact row1486
  · exact row1487

end DistinctCycleLengths.V2K14Moving.GroupChecks
