module
public import DistinctCycleLengths.V2K14MovingAffine05
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0760
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0761
public import DistinctCycleLengths.V2K14GroupEvidence0762
public import DistinctCycleLengths.V2K14GroupEvidence0763
public import DistinctCycleLengths.V2K14Shape14
public import DistinctCycleLengths.V2K14GroupEvidence0764
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0765
public import DistinctCycleLengths.V2K14GroupEvidence0766
public import DistinctCycleLengths.V2K14GroupEvidence0767
public import DistinctCycleLengths.V2K14Shape17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row760 : RowHistogram (V2K14MovingAffine05.part15[0]) := by
  let r := V2K14MovingAffine05.part15[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R760.groups R760.strict
  · rw [show r.sourceIndex = 791 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R760.tape R760.word (explicit_masks _) R760.groups
      R760.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R760.weights by decide +kernel]
        exact R760.endpoints_ok) (sorted_of_strict _ R760.strict)

theorem row761 : RowHistogram (V2K14MovingAffine05.part15[1]) := by
  let r := V2K14MovingAffine05.part15[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R761.groups R761.strict
  · rw [show r.sourceIndex = 792 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R761.tape R761.word (explicit_masks _) R761.groups
      R761.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R761.weights by decide +kernel]
        exact R761.endpoints_ok) (sorted_of_strict _ R761.strict)

theorem row762 : RowHistogram (V2K14MovingAffine05.part15[2]) := by
  let r := V2K14MovingAffine05.part15[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R762.groups R762.strict
  · rw [show r.sourceIndex = 793 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R762.tape R762.word (explicit_masks _) R762.groups
      R762.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R762.weights by decide +kernel]
        exact R762.endpoints_ok) (sorted_of_strict _ R762.strict)

theorem row763 : RowHistogram (V2K14MovingAffine05.part15[3]) := by
  let r := V2K14MovingAffine05.part15[3]
  let s := Spectra.shape58
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R763.groups R763.strict
  · rw [show r.sourceIndex = 794 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R763.tape R763.word (explicit_masks _) R763.groups
      R763.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R763.weights by decide +kernel]
        exact R763.endpoints_ok) (sorted_of_strict _ R763.strict)

theorem row764 : RowHistogram (V2K14MovingAffine05.part15[4]) := by
  let r := V2K14MovingAffine05.part15[4]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R764.groups R764.strict
  · rw [show r.sourceIndex = 795 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R764.tape R764.word (explicit_masks _) R764.groups
      R764.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R764.weights by decide +kernel]
        exact R764.endpoints_ok) (sorted_of_strict _ R764.strict)

theorem row765 : RowHistogram (V2K14MovingAffine05.part15[5]) := by
  let r := V2K14MovingAffine05.part15[5]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R765.groups R765.strict
  · rw [show r.sourceIndex = 796 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R765.tape R765.word (explicit_masks _) R765.groups
      R765.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R765.weights by decide +kernel]
        exact R765.endpoints_ok) (sorted_of_strict _ R765.strict)

theorem row766 : RowHistogram (V2K14MovingAffine05.part15[6]) := by
  let r := V2K14MovingAffine05.part15[6]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R766.groups R766.strict
  · rw [show r.sourceIndex = 797 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R766.tape R766.word (explicit_masks _) R766.groups
      R766.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R766.weights by decide +kernel]
        exact R766.endpoints_ok) (sorted_of_strict _ R766.strict)

theorem row767 : RowHistogram (V2K14MovingAffine05.part15[7]) := by
  let r := V2K14MovingAffine05.part15[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R767.groups R767.strict
  · rw [show r.sourceIndex = 798 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R767.tape R767.word (explicit_masks _) R767.groups
      R767.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R767.weights by decide +kernel]
        exact R767.endpoints_ok) (sorted_of_strict _ R767.strict)

theorem V2K14GroupRows095_covered : ∀ r ∈ V2K14MovingAffine05.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row760
  · exact row761
  · exact row762
  · exact row763
  · exact row764
  · exact row765
  · exact row766
  · exact row767

end DistinctCycleLengths.V2K14Moving.GroupChecks
