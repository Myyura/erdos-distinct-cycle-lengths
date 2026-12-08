module
public import DistinctCycleLengths.V2K14MovingAffine12
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1560
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1561
public import DistinctCycleLengths.V2K14Shape21
public import DistinctCycleLengths.V2K14GroupEvidence1562
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1563
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence1564
public import DistinctCycleLengths.V2K14GroupEvidence1565
public import DistinctCycleLengths.V2K14Shape14
public import DistinctCycleLengths.V2K14GroupEvidence1566
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1567

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1560 : RowHistogram (V2K14MovingAffine12.part3[0]) := by
  let r := V2K14MovingAffine12.part3[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1560.groups R1560.strict
  · rw [show r.sourceIndex = 1604 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1560.tape R1560.word (explicit_masks _) R1560.groups
      R1560.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1560.weights by decide +kernel]
        exact R1560.endpoints_ok) (sorted_of_strict _ R1560.strict)

theorem row1561 : RowHistogram (V2K14MovingAffine12.part3[1]) := by
  let r := V2K14MovingAffine12.part3[1]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1561.groups R1561.strict
  · rw [show r.sourceIndex = 1605 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1561.tape R1561.word (explicit_masks _) R1561.groups
      R1561.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1561.weights by decide +kernel]
        exact R1561.endpoints_ok) (sorted_of_strict _ R1561.strict)

theorem row1562 : RowHistogram (V2K14MovingAffine12.part3[2]) := by
  let r := V2K14MovingAffine12.part3[2]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1562.groups R1562.strict
  · rw [show r.sourceIndex = 1606 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1562.tape R1562.word (explicit_masks _) R1562.groups
      R1562.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1562.weights by decide +kernel]
        exact R1562.endpoints_ok) (sorted_of_strict _ R1562.strict)

theorem row1563 : RowHistogram (V2K14MovingAffine12.part3[3]) := by
  let r := V2K14MovingAffine12.part3[3]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1563.groups R1563.strict
  · rw [show r.sourceIndex = 1607 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1563.tape R1563.word (explicit_masks _) R1563.groups
      R1563.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1563.weights by decide +kernel]
        exact R1563.endpoints_ok) (sorted_of_strict _ R1563.strict)

theorem row1564 : RowHistogram (V2K14MovingAffine12.part3[4]) := by
  let r := V2K14MovingAffine12.part3[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1564.groups R1564.strict
  · rw [show r.sourceIndex = 1608 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1564.tape R1564.word (explicit_masks _) R1564.groups
      R1564.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1564.weights by decide +kernel]
        exact R1564.endpoints_ok) (sorted_of_strict _ R1564.strict)

theorem row1565 : RowHistogram (V2K14MovingAffine12.part3[5]) := by
  let r := V2K14MovingAffine12.part3[5]
  let s := Spectra.shape58
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1565.groups R1565.strict
  · rw [show r.sourceIndex = 1609 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1565.tape R1565.word (explicit_masks _) R1565.groups
      R1565.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1565.weights by decide +kernel]
        exact R1565.endpoints_ok) (sorted_of_strict _ R1565.strict)

theorem row1566 : RowHistogram (V2K14MovingAffine12.part3[6]) := by
  let r := V2K14MovingAffine12.part3[6]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1566.groups R1566.strict
  · rw [show r.sourceIndex = 1610 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1566.tape R1566.word (explicit_masks _) R1566.groups
      R1566.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1566.weights by decide +kernel]
        exact R1566.endpoints_ok) (sorted_of_strict _ R1566.strict)

theorem row1567 : RowHistogram (V2K14MovingAffine12.part3[7]) := by
  let r := V2K14MovingAffine12.part3[7]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1567.groups R1567.strict
  · rw [show r.sourceIndex = 1611 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1567.tape R1567.word (explicit_masks _) R1567.groups
      R1567.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1567.weights by decide +kernel]
        exact R1567.endpoints_ok) (sorted_of_strict _ R1567.strict)

theorem V2K14GroupRows195_covered : ∀ r ∈ V2K14MovingAffine12.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1560
  · exact row1561
  · exact row1562
  · exact row1563
  · exact row1564
  · exact row1565
  · exact row1566
  · exact row1567

end DistinctCycleLengths.V2K14Moving.GroupChecks
