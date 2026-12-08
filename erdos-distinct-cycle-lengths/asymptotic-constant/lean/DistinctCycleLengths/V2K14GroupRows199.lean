module
public import DistinctCycleLengths.V2K14MovingAffine12
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1592
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1593
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1594
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1595
public import DistinctCycleLengths.V2K14GroupEvidence1596
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence1597
public import DistinctCycleLengths.V2K14GroupEvidence1598
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1599

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1592 : RowHistogram (V2K14MovingAffine12.part7[0]) := by
  let r := V2K14MovingAffine12.part7[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1592.groups R1592.strict
  · rw [show r.sourceIndex = 1636 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1592.tape R1592.word (explicit_masks _) R1592.groups
      R1592.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1592.weights by decide +kernel]
        exact R1592.endpoints_ok) (sorted_of_strict _ R1592.strict)

theorem row1593 : RowHistogram (V2K14MovingAffine12.part7[1]) := by
  let r := V2K14MovingAffine12.part7[1]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1593.groups R1593.strict
  · rw [show r.sourceIndex = 1637 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1593.tape R1593.word (explicit_masks _) R1593.groups
      R1593.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1593.weights by decide +kernel]
        exact R1593.endpoints_ok) (sorted_of_strict _ R1593.strict)

theorem row1594 : RowHistogram (V2K14MovingAffine12.part7[2]) := by
  let r := V2K14MovingAffine12.part7[2]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1594.groups R1594.strict
  · rw [show r.sourceIndex = 1638 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1594.tape R1594.word (explicit_masks _) R1594.groups
      R1594.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1594.weights by decide +kernel]
        exact R1594.endpoints_ok) (sorted_of_strict _ R1594.strict)

theorem row1595 : RowHistogram (V2K14MovingAffine12.part7[3]) := by
  let r := V2K14MovingAffine12.part7[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1595.groups R1595.strict
  · rw [show r.sourceIndex = 1639 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1595.tape R1595.word (explicit_masks _) R1595.groups
      R1595.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1595.weights by decide +kernel]
        exact R1595.endpoints_ok) (sorted_of_strict _ R1595.strict)

theorem row1596 : RowHistogram (V2K14MovingAffine12.part7[4]) := by
  let r := V2K14MovingAffine12.part7[4]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1596.groups R1596.strict
  · rw [show r.sourceIndex = 1640 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1596.tape R1596.word (explicit_masks _) R1596.groups
      R1596.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1596.weights by decide +kernel]
        exact R1596.endpoints_ok) (sorted_of_strict _ R1596.strict)

theorem row1597 : RowHistogram (V2K14MovingAffine12.part7[5]) := by
  let r := V2K14MovingAffine12.part7[5]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1597.groups R1597.strict
  · rw [show r.sourceIndex = 1641 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1597.tape R1597.word (explicit_masks _) R1597.groups
      R1597.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1597.weights by decide +kernel]
        exact R1597.endpoints_ok) (sorted_of_strict _ R1597.strict)

theorem row1598 : RowHistogram (V2K14MovingAffine12.part7[6]) := by
  let r := V2K14MovingAffine12.part7[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1598.groups R1598.strict
  · rw [show r.sourceIndex = 1642 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1598.tape R1598.word (explicit_masks _) R1598.groups
      R1598.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1598.weights by decide +kernel]
        exact R1598.endpoints_ok) (sorted_of_strict _ R1598.strict)

theorem row1599 : RowHistogram (V2K14MovingAffine12.part7[7]) := by
  let r := V2K14MovingAffine12.part7[7]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1599.groups R1599.strict
  · rw [show r.sourceIndex = 1643 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1599.tape R1599.word (explicit_masks _) R1599.groups
      R1599.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1599.weights by decide +kernel]
        exact R1599.endpoints_ok) (sorted_of_strict _ R1599.strict)

theorem V2K14GroupRows199_covered : ∀ r ∈ V2K14MovingAffine12.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1592
  · exact row1593
  · exact row1594
  · exact row1595
  · exact row1596
  · exact row1597
  · exact row1598
  · exact row1599

end DistinctCycleLengths.V2K14Moving.GroupChecks
