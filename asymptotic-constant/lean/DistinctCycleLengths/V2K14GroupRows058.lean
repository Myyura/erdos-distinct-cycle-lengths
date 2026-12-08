module
public import DistinctCycleLengths.V2K14MovingAffine03
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0464
public import DistinctCycleLengths.V2K14Shape18
public import DistinctCycleLengths.V2K14GroupEvidence0465
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0466
public import DistinctCycleLengths.V2K14GroupEvidence0467
public import DistinctCycleLengths.V2K14GroupEvidence0468
public import DistinctCycleLengths.V2K14GroupEvidence0469
public import DistinctCycleLengths.V2K14GroupEvidence0470
public import DistinctCycleLengths.V2K14GroupEvidence0471

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row464 : RowHistogram (V2K14MovingAffine03.part10[0]) := by
  let r := V2K14MovingAffine03.part10[0]
  let s := Spectra.shape72
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R464.groups R464.strict
  · rw [show r.sourceIndex = 495 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R464.tape R464.word (explicit_masks _) R464.groups
      R464.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R464.weights by decide +kernel]
        exact R464.endpoints_ok) (sorted_of_strict _ R464.strict)

theorem row465 : RowHistogram (V2K14MovingAffine03.part10[1]) := by
  let r := V2K14MovingAffine03.part10[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R465.groups R465.strict
  · rw [show r.sourceIndex = 496 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R465.tape R465.word (explicit_masks _) R465.groups
      R465.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R465.weights by decide +kernel]
        exact R465.endpoints_ok) (sorted_of_strict _ R465.strict)

theorem row466 : RowHistogram (V2K14MovingAffine03.part10[2]) := by
  let r := V2K14MovingAffine03.part10[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R466.groups R466.strict
  · rw [show r.sourceIndex = 497 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R466.tape R466.word (explicit_masks _) R466.groups
      R466.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R466.weights by decide +kernel]
        exact R466.endpoints_ok) (sorted_of_strict _ R466.strict)

theorem row467 : RowHistogram (V2K14MovingAffine03.part10[3]) := by
  let r := V2K14MovingAffine03.part10[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R467.groups R467.strict
  · rw [show r.sourceIndex = 498 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R467.tape R467.word (explicit_masks _) R467.groups
      R467.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R467.weights by decide +kernel]
        exact R467.endpoints_ok) (sorted_of_strict _ R467.strict)

theorem row468 : RowHistogram (V2K14MovingAffine03.part10[4]) := by
  let r := V2K14MovingAffine03.part10[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R468.groups R468.strict
  · rw [show r.sourceIndex = 499 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R468.tape R468.word (explicit_masks _) R468.groups
      R468.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R468.weights by decide +kernel]
        exact R468.endpoints_ok) (sorted_of_strict _ R468.strict)

theorem row469 : RowHistogram (V2K14MovingAffine03.part10[5]) := by
  let r := V2K14MovingAffine03.part10[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R469.groups R469.strict
  · rw [show r.sourceIndex = 500 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R469.tape R469.word (explicit_masks _) R469.groups
      R469.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R469.weights by decide +kernel]
        exact R469.endpoints_ok) (sorted_of_strict _ R469.strict)

theorem row470 : RowHistogram (V2K14MovingAffine03.part10[6]) := by
  let r := V2K14MovingAffine03.part10[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R470.groups R470.strict
  · rw [show r.sourceIndex = 501 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R470.tape R470.word (explicit_masks _) R470.groups
      R470.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R470.weights by decide +kernel]
        exact R470.endpoints_ok) (sorted_of_strict _ R470.strict)

theorem row471 : RowHistogram (V2K14MovingAffine03.part10[7]) := by
  let r := V2K14MovingAffine03.part10[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R471.groups R471.strict
  · rw [show r.sourceIndex = 502 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R471.tape R471.word (explicit_masks _) R471.groups
      R471.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R471.weights by decide +kernel]
        exact R471.endpoints_ok) (sorted_of_strict _ R471.strict)

theorem V2K14GroupRows058_covered : ∀ r ∈ V2K14MovingAffine03.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row464
  · exact row465
  · exact row466
  · exact row467
  · exact row468
  · exact row469
  · exact row470
  · exact row471

end DistinctCycleLengths.V2K14Moving.GroupChecks
