module
public import DistinctCycleLengths.V2K14MovingAffine11
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1512
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1513
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1514
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1515
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1516
public import DistinctCycleLengths.V2K14GroupEvidence1517
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence1518
public import DistinctCycleLengths.V2K14GroupEvidence1519

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1512 : RowHistogram (V2K14MovingAffine11.part13[0]) := by
  let r := V2K14MovingAffine11.part13[0]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1512.groups R1512.strict
  · rw [show r.sourceIndex = 1544 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1512.tape R1512.word (explicit_masks _) R1512.groups
      R1512.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1512.weights by decide +kernel]
        exact R1512.endpoints_ok) (sorted_of_strict _ R1512.strict)

theorem row1513 : RowHistogram (V2K14MovingAffine11.part13[1]) := by
  let r := V2K14MovingAffine11.part13[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1513.groups R1513.strict
  · rw [show r.sourceIndex = 1545 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1513.tape R1513.word (explicit_masks _) R1513.groups
      R1513.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1513.weights by decide +kernel]
        exact R1513.endpoints_ok) (sorted_of_strict _ R1513.strict)

theorem row1514 : RowHistogram (V2K14MovingAffine11.part13[2]) := by
  let r := V2K14MovingAffine11.part13[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1514.groups R1514.strict
  · rw [show r.sourceIndex = 1546 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1514.tape R1514.word (explicit_masks _) R1514.groups
      R1514.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1514.weights by decide +kernel]
        exact R1514.endpoints_ok) (sorted_of_strict _ R1514.strict)

theorem row1515 : RowHistogram (V2K14MovingAffine11.part13[3]) := by
  let r := V2K14MovingAffine11.part13[3]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1515.groups R1515.strict
  · rw [show r.sourceIndex = 1547 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1515.tape R1515.word (explicit_masks _) R1515.groups
      R1515.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1515.weights by decide +kernel]
        exact R1515.endpoints_ok) (sorted_of_strict _ R1515.strict)

theorem row1516 : RowHistogram (V2K14MovingAffine11.part13[4]) := by
  let r := V2K14MovingAffine11.part13[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1516.groups R1516.strict
  · rw [show r.sourceIndex = 1548 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1516.tape R1516.word (explicit_masks _) R1516.groups
      R1516.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1516.weights by decide +kernel]
        exact R1516.endpoints_ok) (sorted_of_strict _ R1516.strict)

theorem row1517 : RowHistogram (V2K14MovingAffine11.part13[5]) := by
  let r := V2K14MovingAffine11.part13[5]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1517.groups R1517.strict
  · rw [show r.sourceIndex = 1549 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1517.tape R1517.word (explicit_masks _) R1517.groups
      R1517.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1517.weights by decide +kernel]
        exact R1517.endpoints_ok) (sorted_of_strict _ R1517.strict)

theorem row1518 : RowHistogram (V2K14MovingAffine11.part13[6]) := by
  let r := V2K14MovingAffine11.part13[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1518.groups R1518.strict
  · rw [show r.sourceIndex = 1550 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1518.tape R1518.word (explicit_masks _) R1518.groups
      R1518.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1518.weights by decide +kernel]
        exact R1518.endpoints_ok) (sorted_of_strict _ R1518.strict)

theorem row1519 : RowHistogram (V2K14MovingAffine11.part13[7]) := by
  let r := V2K14MovingAffine11.part13[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1519.groups R1519.strict
  · rw [show r.sourceIndex = 1551 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1519.tape R1519.word (explicit_masks _) R1519.groups
      R1519.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1519.weights by decide +kernel]
        exact R1519.endpoints_ok) (sorted_of_strict _ R1519.strict)

theorem V2K14GroupRows189_covered : ∀ r ∈ V2K14MovingAffine11.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1512
  · exact row1513
  · exact row1514
  · exact row1515
  · exact row1516
  · exact row1517
  · exact row1518
  · exact row1519

end DistinctCycleLengths.V2K14Moving.GroupChecks
