module
public import DistinctCycleLengths.V2K14MovingAffine12
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1624
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1625
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1626
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1627
public import DistinctCycleLengths.V2K14GroupEvidence1628
public import DistinctCycleLengths.V2K14Shape34
public import DistinctCycleLengths.V2K14GroupEvidence1629
public import DistinctCycleLengths.V2K14Shape06
public import DistinctCycleLengths.V2K14GroupEvidence1630
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence1631

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1624 : RowHistogram (V2K14MovingAffine12.part11[0]) := by
  let r := V2K14MovingAffine12.part11[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1624.groups R1624.strict
  · rw [show r.sourceIndex = 1668 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1624.tape R1624.word (explicit_masks _) R1624.groups
      R1624.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1624.weights by decide +kernel]
        exact R1624.endpoints_ok) (sorted_of_strict _ R1624.strict)

theorem row1625 : RowHistogram (V2K14MovingAffine12.part11[1]) := by
  let r := V2K14MovingAffine12.part11[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1625.groups R1625.strict
  · rw [show r.sourceIndex = 1669 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1625.tape R1625.word (explicit_masks _) R1625.groups
      R1625.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1625.weights by decide +kernel]
        exact R1625.endpoints_ok) (sorted_of_strict _ R1625.strict)

theorem row1626 : RowHistogram (V2K14MovingAffine12.part11[2]) := by
  let r := V2K14MovingAffine12.part11[2]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1626.groups R1626.strict
  · rw [show r.sourceIndex = 1670 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1626.tape R1626.word (explicit_masks _) R1626.groups
      R1626.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1626.weights by decide +kernel]
        exact R1626.endpoints_ok) (sorted_of_strict _ R1626.strict)

theorem row1627 : RowHistogram (V2K14MovingAffine12.part11[3]) := by
  let r := V2K14MovingAffine12.part11[3]
  let s := Spectra.shape71
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1627.groups R1627.strict
  · rw [show r.sourceIndex = 1671 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1627.tape R1627.word (explicit_masks _) R1627.groups
      R1627.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1627.weights by decide +kernel]
        exact R1627.endpoints_ok) (sorted_of_strict _ R1627.strict)

theorem row1628 : RowHistogram (V2K14MovingAffine12.part11[4]) := by
  let r := V2K14MovingAffine12.part11[4]
  let s := Spectra.shape138
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1628.groups R1628.strict
  · rw [show r.sourceIndex = 1672 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R1628.tape R1628.word (explicit_masks _) R1628.groups
      R1628.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1628.weights by decide +kernel]
        exact R1628.endpoints_ok) (sorted_of_strict _ R1628.strict)

theorem row1629 : RowHistogram (V2K14MovingAffine12.part11[5]) := by
  let r := V2K14MovingAffine12.part11[5]
  let s := Spectra.shape26
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1629.groups R1629.strict
  · rw [show r.sourceIndex = 1673 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1629.tape R1629.word (explicit_masks _) R1629.groups
      R1629.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1629.weights by decide +kernel]
        exact R1629.endpoints_ok) (sorted_of_strict _ R1629.strict)

theorem row1630 : RowHistogram (V2K14MovingAffine12.part11[6]) := by
  let r := V2K14MovingAffine12.part11[6]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1630.groups R1630.strict
  · rw [show r.sourceIndex = 1674 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1630.tape R1630.word (explicit_masks _) R1630.groups
      R1630.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1630.weights by decide +kernel]
        exact R1630.endpoints_ok) (sorted_of_strict _ R1630.strict)

theorem row1631 : RowHistogram (V2K14MovingAffine12.part11[7]) := by
  let r := V2K14MovingAffine12.part11[7]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1631.groups R1631.strict
  · rw [show r.sourceIndex = 1675 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1631.tape R1631.word (explicit_masks _) R1631.groups
      R1631.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1631.weights by decide +kernel]
        exact R1631.endpoints_ok) (sorted_of_strict _ R1631.strict)

theorem V2K14GroupRows203_covered : ∀ r ∈ V2K14MovingAffine12.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1624
  · exact row1625
  · exact row1626
  · exact row1627
  · exact row1628
  · exact row1629
  · exact row1630
  · exact row1631

end DistinctCycleLengths.V2K14Moving.GroupChecks
