module
public import DistinctCycleLengths.V2K14MovingAffine03
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0408
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0409
public import DistinctCycleLengths.V2K14GroupEvidence0410
public import DistinctCycleLengths.V2K14GroupEvidence0411
public import DistinctCycleLengths.V2K14GroupEvidence0412
public import DistinctCycleLengths.V2K14GroupEvidence0413
public import DistinctCycleLengths.V2K14GroupEvidence0414
public import DistinctCycleLengths.V2K14GroupEvidence0415

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row408 : RowHistogram (V2K14MovingAffine03.part3[0]) := by
  let r := V2K14MovingAffine03.part3[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R408.groups R408.strict
  · rw [show r.sourceIndex = 439 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R408.tape R408.word (explicit_masks _) R408.groups
      R408.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R408.weights by decide +kernel]
        exact R408.endpoints_ok) (sorted_of_strict _ R408.strict)

theorem row409 : RowHistogram (V2K14MovingAffine03.part3[1]) := by
  let r := V2K14MovingAffine03.part3[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R409.groups R409.strict
  · rw [show r.sourceIndex = 440 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R409.tape R409.word (explicit_masks _) R409.groups
      R409.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R409.weights by decide +kernel]
        exact R409.endpoints_ok) (sorted_of_strict _ R409.strict)

theorem row410 : RowHistogram (V2K14MovingAffine03.part3[2]) := by
  let r := V2K14MovingAffine03.part3[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R410.groups R410.strict
  · rw [show r.sourceIndex = 441 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R410.tape R410.word (explicit_masks _) R410.groups
      R410.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R410.weights by decide +kernel]
        exact R410.endpoints_ok) (sorted_of_strict _ R410.strict)

theorem row411 : RowHistogram (V2K14MovingAffine03.part3[3]) := by
  let r := V2K14MovingAffine03.part3[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R411.groups R411.strict
  · rw [show r.sourceIndex = 442 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R411.tape R411.word (explicit_masks _) R411.groups
      R411.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R411.weights by decide +kernel]
        exact R411.endpoints_ok) (sorted_of_strict _ R411.strict)

theorem row412 : RowHistogram (V2K14MovingAffine03.part3[4]) := by
  let r := V2K14MovingAffine03.part3[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R412.groups R412.strict
  · rw [show r.sourceIndex = 443 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R412.tape R412.word (explicit_masks _) R412.groups
      R412.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R412.weights by decide +kernel]
        exact R412.endpoints_ok) (sorted_of_strict _ R412.strict)

theorem row413 : RowHistogram (V2K14MovingAffine03.part3[5]) := by
  let r := V2K14MovingAffine03.part3[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R413.groups R413.strict
  · rw [show r.sourceIndex = 444 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R413.tape R413.word (explicit_masks _) R413.groups
      R413.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R413.weights by decide +kernel]
        exact R413.endpoints_ok) (sorted_of_strict _ R413.strict)

theorem row414 : RowHistogram (V2K14MovingAffine03.part3[6]) := by
  let r := V2K14MovingAffine03.part3[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R414.groups R414.strict
  · rw [show r.sourceIndex = 445 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R414.tape R414.word (explicit_masks _) R414.groups
      R414.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R414.weights by decide +kernel]
        exact R414.endpoints_ok) (sorted_of_strict _ R414.strict)

theorem row415 : RowHistogram (V2K14MovingAffine03.part3[7]) := by
  let r := V2K14MovingAffine03.part3[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R415.groups R415.strict
  · rw [show r.sourceIndex = 446 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R415.tape R415.word (explicit_masks _) R415.groups
      R415.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R415.weights by decide +kernel]
        exact R415.endpoints_ok) (sorted_of_strict _ R415.strict)

theorem V2K14GroupRows051_covered : ∀ r ∈ V2K14MovingAffine03.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row408
  · exact row409
  · exact row410
  · exact row411
  · exact row412
  · exact row413
  · exact row414
  · exact row415

end DistinctCycleLengths.V2K14Moving.GroupChecks
