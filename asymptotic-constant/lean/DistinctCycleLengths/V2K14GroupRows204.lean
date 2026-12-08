module
public import DistinctCycleLengths.V2K14MovingAffine12
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1632
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence1633
public import DistinctCycleLengths.V2K14Shape16
public import DistinctCycleLengths.V2K14GroupEvidence1634
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1635
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1636
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1637
public import DistinctCycleLengths.V2K14GroupEvidence1638
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1639

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1632 : RowHistogram (V2K14MovingAffine12.part12[0]) := by
  let r := V2K14MovingAffine12.part12[0]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1632.groups R1632.strict
  · rw [show r.sourceIndex = 1676 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1632.tape R1632.word (explicit_masks _) R1632.groups
      R1632.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1632.weights by decide +kernel]
        exact R1632.endpoints_ok) (sorted_of_strict _ R1632.strict)

theorem row1633 : RowHistogram (V2K14MovingAffine12.part12[1]) := by
  let r := V2K14MovingAffine12.part12[1]
  let s := Spectra.shape64
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1633.groups R1633.strict
  · rw [show r.sourceIndex = 1677 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1633.tape R1633.word (explicit_masks _) R1633.groups
      R1633.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1633.weights by decide +kernel]
        exact R1633.endpoints_ok) (sorted_of_strict _ R1633.strict)

theorem row1634 : RowHistogram (V2K14MovingAffine12.part12[2]) := by
  let r := V2K14MovingAffine12.part12[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1634.groups R1634.strict
  · rw [show r.sourceIndex = 1678 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1634.tape R1634.word (explicit_masks _) R1634.groups
      R1634.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1634.weights by decide +kernel]
        exact R1634.endpoints_ok) (sorted_of_strict _ R1634.strict)

theorem row1635 : RowHistogram (V2K14MovingAffine12.part12[3]) := by
  let r := V2K14MovingAffine12.part12[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1635.groups R1635.strict
  · rw [show r.sourceIndex = 1679 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1635.tape R1635.word (explicit_masks _) R1635.groups
      R1635.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1635.weights by decide +kernel]
        exact R1635.endpoints_ok) (sorted_of_strict _ R1635.strict)

theorem row1636 : RowHistogram (V2K14MovingAffine12.part12[4]) := by
  let r := V2K14MovingAffine12.part12[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1636.groups R1636.strict
  · rw [show r.sourceIndex = 1680 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1636.tape R1636.word (explicit_masks _) R1636.groups
      R1636.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1636.weights by decide +kernel]
        exact R1636.endpoints_ok) (sorted_of_strict _ R1636.strict)

theorem row1637 : RowHistogram (V2K14MovingAffine12.part12[5]) := by
  let r := V2K14MovingAffine12.part12[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1637.groups R1637.strict
  · rw [show r.sourceIndex = 1681 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1637.tape R1637.word (explicit_masks _) R1637.groups
      R1637.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1637.weights by decide +kernel]
        exact R1637.endpoints_ok) (sorted_of_strict _ R1637.strict)

theorem row1638 : RowHistogram (V2K14MovingAffine12.part12[6]) := by
  let r := V2K14MovingAffine12.part12[6]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1638.groups R1638.strict
  · rw [show r.sourceIndex = 1682 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1638.tape R1638.word (explicit_masks _) R1638.groups
      R1638.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1638.weights by decide +kernel]
        exact R1638.endpoints_ok) (sorted_of_strict _ R1638.strict)

theorem row1639 : RowHistogram (V2K14MovingAffine12.part12[7]) := by
  let r := V2K14MovingAffine12.part12[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1639.groups R1639.strict
  · rw [show r.sourceIndex = 1683 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1639.tape R1639.word (explicit_masks _) R1639.groups
      R1639.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1639.weights by decide +kernel]
        exact R1639.endpoints_ok) (sorted_of_strict _ R1639.strict)

theorem V2K14GroupRows204_covered : ∀ r ∈ V2K14MovingAffine12.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1632
  · exact row1633
  · exact row1634
  · exact row1635
  · exact row1636
  · exact row1637
  · exact row1638
  · exact row1639

end DistinctCycleLengths.V2K14Moving.GroupChecks
