module
public import DistinctCycleLengths.V2K14MovingAffine04
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0600
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0601
public import DistinctCycleLengths.V2K14GroupEvidence0602
public import DistinctCycleLengths.V2K14Shape11
public import DistinctCycleLengths.V2K14GroupEvidence0603
public import DistinctCycleLengths.V2K14GroupEvidence0604
public import DistinctCycleLengths.V2K14GroupEvidence0605
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0606
public import DistinctCycleLengths.V2K14GroupEvidence0607

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row600 : RowHistogram (V2K14MovingAffine04.part11[0]) := by
  let r := V2K14MovingAffine04.part11[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R600.groups R600.strict
  · rw [show r.sourceIndex = 631 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R600.tape R600.word (explicit_masks _) R600.groups
      R600.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R600.weights by decide +kernel]
        exact R600.endpoints_ok) (sorted_of_strict _ R600.strict)

theorem row601 : RowHistogram (V2K14MovingAffine04.part11[1]) := by
  let r := V2K14MovingAffine04.part11[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R601.groups R601.strict
  · rw [show r.sourceIndex = 632 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R601.tape R601.word (explicit_masks _) R601.groups
      R601.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R601.weights by decide +kernel]
        exact R601.endpoints_ok) (sorted_of_strict _ R601.strict)

theorem row602 : RowHistogram (V2K14MovingAffine04.part11[2]) := by
  let r := V2K14MovingAffine04.part11[2]
  let s := Spectra.shape44
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R602.groups R602.strict
  · rw [show r.sourceIndex = 633 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R602.tape R602.word (explicit_masks _) R602.groups
      R602.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R602.weights by decide +kernel]
        exact R602.endpoints_ok) (sorted_of_strict _ R602.strict)

theorem row603 : RowHistogram (V2K14MovingAffine04.part11[3]) := by
  let r := V2K14MovingAffine04.part11[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R603.groups R603.strict
  · rw [show r.sourceIndex = 634 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R603.tape R603.word (explicit_masks _) R603.groups
      R603.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R603.weights by decide +kernel]
        exact R603.endpoints_ok) (sorted_of_strict _ R603.strict)

theorem row604 : RowHistogram (V2K14MovingAffine04.part11[4]) := by
  let r := V2K14MovingAffine04.part11[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R604.groups R604.strict
  · rw [show r.sourceIndex = 635 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R604.tape R604.word (explicit_masks _) R604.groups
      R604.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R604.weights by decide +kernel]
        exact R604.endpoints_ok) (sorted_of_strict _ R604.strict)

theorem row605 : RowHistogram (V2K14MovingAffine04.part11[5]) := by
  let r := V2K14MovingAffine04.part11[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R605.groups R605.strict
  · rw [show r.sourceIndex = 636 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R605.tape R605.word (explicit_masks _) R605.groups
      R605.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R605.weights by decide +kernel]
        exact R605.endpoints_ok) (sorted_of_strict _ R605.strict)

theorem row606 : RowHistogram (V2K14MovingAffine04.part11[6]) := by
  let r := V2K14MovingAffine04.part11[6]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R606.groups R606.strict
  · rw [show r.sourceIndex = 637 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R606.tape R606.word (explicit_masks _) R606.groups
      R606.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R606.weights by decide +kernel]
        exact R606.endpoints_ok) (sorted_of_strict _ R606.strict)

theorem row607 : RowHistogram (V2K14MovingAffine04.part11[7]) := by
  let r := V2K14MovingAffine04.part11[7]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R607.groups R607.strict
  · rw [show r.sourceIndex = 638 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R607.tape R607.word (explicit_masks _) R607.groups
      R607.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R607.weights by decide +kernel]
        exact R607.endpoints_ok) (sorted_of_strict _ R607.strict)

theorem V2K14GroupRows075_covered : ∀ r ∈ V2K14MovingAffine04.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row600
  · exact row601
  · exact row602
  · exact row603
  · exact row604
  · exact row605
  · exact row606
  · exact row607

end DistinctCycleLengths.V2K14Moving.GroupChecks
