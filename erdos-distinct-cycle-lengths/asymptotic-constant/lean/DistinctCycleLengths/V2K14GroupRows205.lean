module
public import DistinctCycleLengths.V2K14MovingAffine12
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1640
public import DistinctCycleLengths.V2K14Shape11
public import DistinctCycleLengths.V2K14GroupEvidence1641
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence1642
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1643
public import DistinctCycleLengths.V2K14Shape14
public import DistinctCycleLengths.V2K14GroupEvidence1644
public import DistinctCycleLengths.V2K14GroupEvidence1645
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1646
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence1647

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1640 : RowHistogram (V2K14MovingAffine12.part13[0]) := by
  let r := V2K14MovingAffine12.part13[0]
  let s := Spectra.shape45
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1640.groups R1640.strict
  · rw [show r.sourceIndex = 1684 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1640.tape R1640.word (explicit_masks _) R1640.groups
      R1640.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1640.weights by decide +kernel]
        exact R1640.endpoints_ok) (sorted_of_strict _ R1640.strict)

theorem row1641 : RowHistogram (V2K14MovingAffine12.part13[1]) := by
  let r := V2K14MovingAffine12.part13[1]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1641.groups R1641.strict
  · rw [show r.sourceIndex = 1685 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1641.tape R1641.word (explicit_masks _) R1641.groups
      R1641.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1641.weights by decide +kernel]
        exact R1641.endpoints_ok) (sorted_of_strict _ R1641.strict)

theorem row1642 : RowHistogram (V2K14MovingAffine12.part13[2]) := by
  let r := V2K14MovingAffine12.part13[2]
  let s := Spectra.shape70
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1642.groups R1642.strict
  · rw [show r.sourceIndex = 1686 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1642.tape R1642.word (explicit_masks _) R1642.groups
      R1642.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1642.weights by decide +kernel]
        exact R1642.endpoints_ok) (sorted_of_strict _ R1642.strict)

theorem row1643 : RowHistogram (V2K14MovingAffine12.part13[3]) := by
  let r := V2K14MovingAffine12.part13[3]
  let s := Spectra.shape58
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1643.groups R1643.strict
  · rw [show r.sourceIndex = 1687 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1643.tape R1643.word (explicit_masks _) R1643.groups
      R1643.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1643.weights by decide +kernel]
        exact R1643.endpoints_ok) (sorted_of_strict _ R1643.strict)

theorem row1644 : RowHistogram (V2K14MovingAffine12.part13[4]) := by
  let r := V2K14MovingAffine12.part13[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1644.groups R1644.strict
  · rw [show r.sourceIndex = 1688 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1644.tape R1644.word (explicit_masks _) R1644.groups
      R1644.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1644.weights by decide +kernel]
        exact R1644.endpoints_ok) (sorted_of_strict _ R1644.strict)

theorem row1645 : RowHistogram (V2K14MovingAffine12.part13[5]) := by
  let r := V2K14MovingAffine12.part13[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1645.groups R1645.strict
  · rw [show r.sourceIndex = 1689 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1645.tape R1645.word (explicit_masks _) R1645.groups
      R1645.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1645.weights by decide +kernel]
        exact R1645.endpoints_ok) (sorted_of_strict _ R1645.strict)

theorem row1646 : RowHistogram (V2K14MovingAffine12.part13[6]) := by
  let r := V2K14MovingAffine12.part13[6]
  let s := Spectra.shape101
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1646.groups R1646.strict
  · rw [show r.sourceIndex = 1690 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1646.tape R1646.word (explicit_masks _) R1646.groups
      R1646.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1646.weights by decide +kernel]
        exact R1646.endpoints_ok) (sorted_of_strict _ R1646.strict)

theorem row1647 : RowHistogram (V2K14MovingAffine12.part13[7]) := by
  let r := V2K14MovingAffine12.part13[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1647.groups R1647.strict
  · rw [show r.sourceIndex = 1691 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1647.tape R1647.word (explicit_masks _) R1647.groups
      R1647.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1647.weights by decide +kernel]
        exact R1647.endpoints_ok) (sorted_of_strict _ R1647.strict)

theorem V2K14GroupRows205_covered : ∀ r ∈ V2K14MovingAffine12.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1640
  · exact row1641
  · exact row1642
  · exact row1643
  · exact row1644
  · exact row1645
  · exact row1646
  · exact row1647

end DistinctCycleLengths.V2K14Moving.GroupChecks
