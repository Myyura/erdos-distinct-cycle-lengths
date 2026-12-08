module
public import DistinctCycleLengths.V2K14MovingAffine04
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0632
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0633
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0634
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0635
public import DistinctCycleLengths.V2K14GroupEvidence0636
public import DistinctCycleLengths.V2K14GroupEvidence0637
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0638
public import DistinctCycleLengths.V2K14GroupEvidence0639

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row632 : RowHistogram (V2K14MovingAffine04.part15[0]) := by
  let r := V2K14MovingAffine04.part15[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R632.groups R632.strict
  · rw [show r.sourceIndex = 663 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R632.tape R632.word (explicit_masks _) R632.groups
      R632.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R632.weights by decide +kernel]
        exact R632.endpoints_ok) (sorted_of_strict _ R632.strict)

theorem row633 : RowHistogram (V2K14MovingAffine04.part15[1]) := by
  let r := V2K14MovingAffine04.part15[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R633.groups R633.strict
  · rw [show r.sourceIndex = 664 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R633.tape R633.word (explicit_masks _) R633.groups
      R633.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R633.weights by decide +kernel]
        exact R633.endpoints_ok) (sorted_of_strict _ R633.strict)

theorem row634 : RowHistogram (V2K14MovingAffine04.part15[2]) := by
  let r := V2K14MovingAffine04.part15[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R634.groups R634.strict
  · rw [show r.sourceIndex = 665 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R634.tape R634.word (explicit_masks _) R634.groups
      R634.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R634.weights by decide +kernel]
        exact R634.endpoints_ok) (sorted_of_strict _ R634.strict)

theorem row635 : RowHistogram (V2K14MovingAffine04.part15[3]) := by
  let r := V2K14MovingAffine04.part15[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R635.groups R635.strict
  · rw [show r.sourceIndex = 666 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R635.tape R635.word (explicit_masks _) R635.groups
      R635.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R635.weights by decide +kernel]
        exact R635.endpoints_ok) (sorted_of_strict _ R635.strict)

theorem row636 : RowHistogram (V2K14MovingAffine04.part15[4]) := by
  let r := V2K14MovingAffine04.part15[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R636.groups R636.strict
  · rw [show r.sourceIndex = 667 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R636.tape R636.word (explicit_masks _) R636.groups
      R636.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R636.weights by decide +kernel]
        exact R636.endpoints_ok) (sorted_of_strict _ R636.strict)

theorem row637 : RowHistogram (V2K14MovingAffine04.part15[5]) := by
  let r := V2K14MovingAffine04.part15[5]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R637.groups R637.strict
  · rw [show r.sourceIndex = 668 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R637.tape R637.word (explicit_masks _) R637.groups
      R637.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R637.weights by decide +kernel]
        exact R637.endpoints_ok) (sorted_of_strict _ R637.strict)

theorem row638 : RowHistogram (V2K14MovingAffine04.part15[6]) := by
  let r := V2K14MovingAffine04.part15[6]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R638.groups R638.strict
  · rw [show r.sourceIndex = 669 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R638.tape R638.word (explicit_masks _) R638.groups
      R638.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R638.weights by decide +kernel]
        exact R638.endpoints_ok) (sorted_of_strict _ R638.strict)

theorem row639 : RowHistogram (V2K14MovingAffine04.part15[7]) := by
  let r := V2K14MovingAffine04.part15[7]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R639.groups R639.strict
  · rw [show r.sourceIndex = 670 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R639.tape R639.word (explicit_masks _) R639.groups
      R639.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R639.weights by decide +kernel]
        exact R639.endpoints_ok) (sorted_of_strict _ R639.strict)

theorem V2K14GroupRows079_covered : ∀ r ∈ V2K14MovingAffine04.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row632
  · exact row633
  · exact row634
  · exact row635
  · exact row636
  · exact row637
  · exact row638
  · exact row639

end DistinctCycleLengths.V2K14Moving.GroupChecks
