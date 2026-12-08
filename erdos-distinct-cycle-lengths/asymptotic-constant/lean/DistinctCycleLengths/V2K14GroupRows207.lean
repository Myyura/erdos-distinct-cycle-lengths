module
public import DistinctCycleLengths.V2K14MovingAffine12
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1656
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence1657
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence1658
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1659
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1660
public import DistinctCycleLengths.V2K14Shape15
public import DistinctCycleLengths.V2K14GroupEvidence1661
public import DistinctCycleLengths.V2K14GroupEvidence1662
public import DistinctCycleLengths.V2K14GroupEvidence1663

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1656 : RowHistogram (V2K14MovingAffine12.part15[0]) := by
  let r := V2K14MovingAffine12.part15[0]
  let s := Spectra.shape4
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1656.groups R1656.strict
  · rw [show r.sourceIndex = 1700 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1656.tape R1656.word (explicit_masks _) R1656.groups
      R1656.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1656.weights by decide +kernel]
        exact R1656.endpoints_ok) (sorted_of_strict _ R1656.strict)

theorem row1657 : RowHistogram (V2K14MovingAffine12.part15[1]) := by
  let r := V2K14MovingAffine12.part15[1]
  let s := Spectra.shape83
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1657.groups R1657.strict
  · rw [show r.sourceIndex = 1701 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1657.tape R1657.word (explicit_masks _) R1657.groups
      R1657.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1657.weights by decide +kernel]
        exact R1657.endpoints_ok) (sorted_of_strict _ R1657.strict)

theorem row1658 : RowHistogram (V2K14MovingAffine12.part15[2]) := by
  let r := V2K14MovingAffine12.part15[2]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1658.groups R1658.strict
  · rw [show r.sourceIndex = 1702 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1658.tape R1658.word (explicit_masks _) R1658.groups
      R1658.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1658.weights by decide +kernel]
        exact R1658.endpoints_ok) (sorted_of_strict _ R1658.strict)

theorem row1659 : RowHistogram (V2K14MovingAffine12.part15[3]) := by
  let r := V2K14MovingAffine12.part15[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1659.groups R1659.strict
  · rw [show r.sourceIndex = 1703 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1659.tape R1659.word (explicit_masks _) R1659.groups
      R1659.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1659.weights by decide +kernel]
        exact R1659.endpoints_ok) (sorted_of_strict _ R1659.strict)

theorem row1660 : RowHistogram (V2K14MovingAffine12.part15[4]) := by
  let r := V2K14MovingAffine12.part15[4]
  let s := Spectra.shape63
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1660.groups R1660.strict
  · rw [show r.sourceIndex = 1704 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1660.tape R1660.word (explicit_masks _) R1660.groups
      R1660.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1660.weights by decide +kernel]
        exact R1660.endpoints_ok) (sorted_of_strict _ R1660.strict)

theorem row1661 : RowHistogram (V2K14MovingAffine12.part15[5]) := by
  let r := V2K14MovingAffine12.part15[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1661.groups R1661.strict
  · rw [show r.sourceIndex = 1705 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1661.tape R1661.word (explicit_masks _) R1661.groups
      R1661.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1661.weights by decide +kernel]
        exact R1661.endpoints_ok) (sorted_of_strict _ R1661.strict)

theorem row1662 : RowHistogram (V2K14MovingAffine12.part15[6]) := by
  let r := V2K14MovingAffine12.part15[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1662.groups R1662.strict
  · rw [show r.sourceIndex = 1706 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1662.tape R1662.word (explicit_masks _) R1662.groups
      R1662.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1662.weights by decide +kernel]
        exact R1662.endpoints_ok) (sorted_of_strict _ R1662.strict)

theorem row1663 : RowHistogram (V2K14MovingAffine12.part15[7]) := by
  let r := V2K14MovingAffine12.part15[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1663.groups R1663.strict
  · rw [show r.sourceIndex = 1707 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1663.tape R1663.word (explicit_masks _) R1663.groups
      R1663.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1663.weights by decide +kernel]
        exact R1663.endpoints_ok) (sorted_of_strict _ R1663.strict)

theorem V2K14GroupRows207_covered : ∀ r ∈ V2K14MovingAffine12.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1656
  · exact row1657
  · exact row1658
  · exact row1659
  · exact row1660
  · exact row1661
  · exact row1662
  · exact row1663

end DistinctCycleLengths.V2K14Moving.GroupChecks
