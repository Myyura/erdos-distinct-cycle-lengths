module
public import DistinctCycleLengths.V2K14MovingAffine12
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1584
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1585
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence1586
public import DistinctCycleLengths.V2K14Shape11
public import DistinctCycleLengths.V2K14GroupEvidence1587
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1588
public import DistinctCycleLengths.V2K14GroupEvidence1589
public import DistinctCycleLengths.V2K14GroupEvidence1590
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1591

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1584 : RowHistogram (V2K14MovingAffine12.part6[0]) := by
  let r := V2K14MovingAffine12.part6[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1584.groups R1584.strict
  · rw [show r.sourceIndex = 1628 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1584.tape R1584.word (explicit_masks _) R1584.groups
      R1584.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1584.weights by decide +kernel]
        exact R1584.endpoints_ok) (sorted_of_strict _ R1584.strict)

theorem row1585 : RowHistogram (V2K14MovingAffine12.part6[1]) := by
  let r := V2K14MovingAffine12.part6[1]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1585.groups R1585.strict
  · rw [show r.sourceIndex = 1629 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1585.tape R1585.word (explicit_masks _) R1585.groups
      R1585.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1585.weights by decide +kernel]
        exact R1585.endpoints_ok) (sorted_of_strict _ R1585.strict)

theorem row1586 : RowHistogram (V2K14MovingAffine12.part6[2]) := by
  let r := V2K14MovingAffine12.part6[2]
  let s := Spectra.shape44
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1586.groups R1586.strict
  · rw [show r.sourceIndex = 1630 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1586.tape R1586.word (explicit_masks _) R1586.groups
      R1586.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1586.weights by decide +kernel]
        exact R1586.endpoints_ok) (sorted_of_strict _ R1586.strict)

theorem row1587 : RowHistogram (V2K14MovingAffine12.part6[3]) := by
  let r := V2K14MovingAffine12.part6[3]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1587.groups R1587.strict
  · rw [show r.sourceIndex = 1631 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1587.tape R1587.word (explicit_masks _) R1587.groups
      R1587.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1587.weights by decide +kernel]
        exact R1587.endpoints_ok) (sorted_of_strict _ R1587.strict)

theorem row1588 : RowHistogram (V2K14MovingAffine12.part6[4]) := by
  let r := V2K14MovingAffine12.part6[4]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1588.groups R1588.strict
  · rw [show r.sourceIndex = 1632 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1588.tape R1588.word (explicit_masks _) R1588.groups
      R1588.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1588.weights by decide +kernel]
        exact R1588.endpoints_ok) (sorted_of_strict _ R1588.strict)

theorem row1589 : RowHistogram (V2K14MovingAffine12.part6[5]) := by
  let r := V2K14MovingAffine12.part6[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1589.groups R1589.strict
  · rw [show r.sourceIndex = 1633 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1589.tape R1589.word (explicit_masks _) R1589.groups
      R1589.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1589.weights by decide +kernel]
        exact R1589.endpoints_ok) (sorted_of_strict _ R1589.strict)

theorem row1590 : RowHistogram (V2K14MovingAffine12.part6[6]) := by
  let r := V2K14MovingAffine12.part6[6]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1590.groups R1590.strict
  · rw [show r.sourceIndex = 1634 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1590.tape R1590.word (explicit_masks _) R1590.groups
      R1590.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1590.weights by decide +kernel]
        exact R1590.endpoints_ok) (sorted_of_strict _ R1590.strict)

theorem row1591 : RowHistogram (V2K14MovingAffine12.part6[7]) := by
  let r := V2K14MovingAffine12.part6[7]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1591.groups R1591.strict
  · rw [show r.sourceIndex = 1635 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1591.tape R1591.word (explicit_masks _) R1591.groups
      R1591.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1591.weights by decide +kernel]
        exact R1591.endpoints_ok) (sorted_of_strict _ R1591.strict)

theorem V2K14GroupRows198_covered : ∀ r ∈ V2K14MovingAffine12.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1584
  · exact row1585
  · exact row1586
  · exact row1587
  · exact row1588
  · exact row1589
  · exact row1590
  · exact row1591

end DistinctCycleLengths.V2K14Moving.GroupChecks
