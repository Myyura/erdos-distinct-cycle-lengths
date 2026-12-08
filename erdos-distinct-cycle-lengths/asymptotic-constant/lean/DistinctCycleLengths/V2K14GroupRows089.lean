module
public import DistinctCycleLengths.V2K14MovingAffine05
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0712
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0713
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0714
public import DistinctCycleLengths.V2K14GroupEvidence0715
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence0716
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0717
public import DistinctCycleLengths.V2K14GroupEvidence0718
public import DistinctCycleLengths.V2K14GroupEvidence0719

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row712 : RowHistogram (V2K14MovingAffine05.part9[0]) := by
  let r := V2K14MovingAffine05.part9[0]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R712.groups R712.strict
  · rw [show r.sourceIndex = 743 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R712.tape R712.word (explicit_masks _) R712.groups
      R712.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R712.weights by decide +kernel]
        exact R712.endpoints_ok) (sorted_of_strict _ R712.strict)

theorem row713 : RowHistogram (V2K14MovingAffine05.part9[1]) := by
  let r := V2K14MovingAffine05.part9[1]
  let s := Spectra.shape18
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R713.groups R713.strict
  · rw [show r.sourceIndex = 744 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R713.tape R713.word (explicit_masks _) R713.groups
      R713.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R713.weights by decide +kernel]
        exact R713.endpoints_ok) (sorted_of_strict _ R713.strict)

theorem row714 : RowHistogram (V2K14MovingAffine05.part9[2]) := by
  let r := V2K14MovingAffine05.part9[2]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R714.groups R714.strict
  · rw [show r.sourceIndex = 745 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R714.tape R714.word (explicit_masks _) R714.groups
      R714.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R714.weights by decide +kernel]
        exact R714.endpoints_ok) (sorted_of_strict _ R714.strict)

theorem row715 : RowHistogram (V2K14MovingAffine05.part9[3]) := by
  let r := V2K14MovingAffine05.part9[3]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R715.groups R715.strict
  · rw [show r.sourceIndex = 746 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R715.tape R715.word (explicit_masks _) R715.groups
      R715.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R715.weights by decide +kernel]
        exact R715.endpoints_ok) (sorted_of_strict _ R715.strict)

theorem row716 : RowHistogram (V2K14MovingAffine05.part9[4]) := by
  let r := V2K14MovingAffine05.part9[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R716.groups R716.strict
  · rw [show r.sourceIndex = 747 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R716.tape R716.word (explicit_masks _) R716.groups
      R716.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R716.weights by decide +kernel]
        exact R716.endpoints_ok) (sorted_of_strict _ R716.strict)

theorem row717 : RowHistogram (V2K14MovingAffine05.part9[5]) := by
  let r := V2K14MovingAffine05.part9[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R717.groups R717.strict
  · rw [show r.sourceIndex = 748 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R717.tape R717.word (explicit_masks _) R717.groups
      R717.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R717.weights by decide +kernel]
        exact R717.endpoints_ok) (sorted_of_strict _ R717.strict)

theorem row718 : RowHistogram (V2K14MovingAffine05.part9[6]) := by
  let r := V2K14MovingAffine05.part9[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R718.groups R718.strict
  · rw [show r.sourceIndex = 749 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R718.tape R718.word (explicit_masks _) R718.groups
      R718.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R718.weights by decide +kernel]
        exact R718.endpoints_ok) (sorted_of_strict _ R718.strict)

theorem row719 : RowHistogram (V2K14MovingAffine05.part9[7]) := by
  let r := V2K14MovingAffine05.part9[7]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R719.groups R719.strict
  · rw [show r.sourceIndex = 750 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R719.tape R719.word (explicit_masks _) R719.groups
      R719.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R719.weights by decide +kernel]
        exact R719.endpoints_ok) (sorted_of_strict _ R719.strict)

theorem V2K14GroupRows089_covered : ∀ r ∈ V2K14MovingAffine05.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row712
  · exact row713
  · exact row714
  · exact row715
  · exact row716
  · exact row717
  · exact row718
  · exact row719

end DistinctCycleLengths.V2K14Moving.GroupChecks
