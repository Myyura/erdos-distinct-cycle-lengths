module
public import DistinctCycleLengths.V2K14MovingAffine05
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0728
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0729
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence0730
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0731
public import DistinctCycleLengths.V2K14GroupEvidence0732
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0733
public import DistinctCycleLengths.V2K14Shape15
public import DistinctCycleLengths.V2K14GroupEvidence0734
public import DistinctCycleLengths.V2K14GroupEvidence0735

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row728 : RowHistogram (V2K14MovingAffine05.part11[0]) := by
  let r := V2K14MovingAffine05.part11[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R728.groups R728.strict
  · rw [show r.sourceIndex = 759 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R728.tape R728.word (explicit_masks _) R728.groups
      R728.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R728.weights by decide +kernel]
        exact R728.endpoints_ok) (sorted_of_strict _ R728.strict)

theorem row729 : RowHistogram (V2K14MovingAffine05.part11[1]) := by
  let r := V2K14MovingAffine05.part11[1]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R729.groups R729.strict
  · rw [show r.sourceIndex = 760 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R729.tape R729.word (explicit_masks _) R729.groups
      R729.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R729.weights by decide +kernel]
        exact R729.endpoints_ok) (sorted_of_strict _ R729.strict)

theorem row730 : RowHistogram (V2K14MovingAffine05.part11[2]) := by
  let r := V2K14MovingAffine05.part11[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R730.groups R730.strict
  · rw [show r.sourceIndex = 761 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R730.tape R730.word (explicit_masks _) R730.groups
      R730.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R730.weights by decide +kernel]
        exact R730.endpoints_ok) (sorted_of_strict _ R730.strict)

theorem row731 : RowHistogram (V2K14MovingAffine05.part11[3]) := by
  let r := V2K14MovingAffine05.part11[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R731.groups R731.strict
  · rw [show r.sourceIndex = 762 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R731.tape R731.word (explicit_masks _) R731.groups
      R731.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R731.weights by decide +kernel]
        exact R731.endpoints_ok) (sorted_of_strict _ R731.strict)

theorem row732 : RowHistogram (V2K14MovingAffine05.part11[4]) := by
  let r := V2K14MovingAffine05.part11[4]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R732.groups R732.strict
  · rw [show r.sourceIndex = 763 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R732.tape R732.word (explicit_masks _) R732.groups
      R732.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R732.weights by decide +kernel]
        exact R732.endpoints_ok) (sorted_of_strict _ R732.strict)

theorem row733 : RowHistogram (V2K14MovingAffine05.part11[5]) := by
  let r := V2K14MovingAffine05.part11[5]
  let s := Spectra.shape60
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R733.groups R733.strict
  · rw [show r.sourceIndex = 764 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R733.tape R733.word (explicit_masks _) R733.groups
      R733.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R733.weights by decide +kernel]
        exact R733.endpoints_ok) (sorted_of_strict _ R733.strict)

theorem row734 : RowHistogram (V2K14MovingAffine05.part11[6]) := by
  let r := V2K14MovingAffine05.part11[6]
  let s := Spectra.shape60
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R734.groups R734.strict
  · rw [show r.sourceIndex = 765 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R734.tape R734.word (explicit_masks _) R734.groups
      R734.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R734.weights by decide +kernel]
        exact R734.endpoints_ok) (sorted_of_strict _ R734.strict)

theorem row735 : RowHistogram (V2K14MovingAffine05.part11[7]) := by
  let r := V2K14MovingAffine05.part11[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R735.groups R735.strict
  · rw [show r.sourceIndex = 766 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R735.tape R735.word (explicit_masks _) R735.groups
      R735.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R735.weights by decide +kernel]
        exact R735.endpoints_ok) (sorted_of_strict _ R735.strict)

theorem V2K14GroupRows091_covered : ∀ r ∈ V2K14MovingAffine05.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row728
  · exact row729
  · exact row730
  · exact row731
  · exact row732
  · exact row733
  · exact row734
  · exact row735

end DistinctCycleLengths.V2K14Moving.GroupChecks
