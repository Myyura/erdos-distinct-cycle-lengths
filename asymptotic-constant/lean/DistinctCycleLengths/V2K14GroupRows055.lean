module
public import DistinctCycleLengths.V2K14MovingAffine03
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0440
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence0441
public import DistinctCycleLengths.V2K14GroupEvidence0442
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence0443
public import DistinctCycleLengths.V2K14GroupEvidence0444
public import DistinctCycleLengths.V2K14GroupEvidence0445
public import DistinctCycleLengths.V2K14GroupEvidence0446
public import DistinctCycleLengths.V2K14GroupEvidence0447

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row440 : RowHistogram (V2K14MovingAffine03.part7[0]) := by
  let r := V2K14MovingAffine03.part7[0]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R440.groups R440.strict
  · rw [show r.sourceIndex = 471 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R440.tape R440.word (explicit_masks _) R440.groups
      R440.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R440.weights by decide +kernel]
        exact R440.endpoints_ok) (sorted_of_strict _ R440.strict)

theorem row441 : RowHistogram (V2K14MovingAffine03.part7[1]) := by
  let r := V2K14MovingAffine03.part7[1]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R441.groups R441.strict
  · rw [show r.sourceIndex = 472 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R441.tape R441.word (explicit_masks _) R441.groups
      R441.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R441.weights by decide +kernel]
        exact R441.endpoints_ok) (sorted_of_strict _ R441.strict)

theorem row442 : RowHistogram (V2K14MovingAffine03.part7[2]) := by
  let r := V2K14MovingAffine03.part7[2]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R442.groups R442.strict
  · rw [show r.sourceIndex = 473 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R442.tape R442.word (explicit_masks _) R442.groups
      R442.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R442.weights by decide +kernel]
        exact R442.endpoints_ok) (sorted_of_strict _ R442.strict)

theorem row443 : RowHistogram (V2K14MovingAffine03.part7[3]) := by
  let r := V2K14MovingAffine03.part7[3]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R443.groups R443.strict
  · rw [show r.sourceIndex = 474 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R443.tape R443.word (explicit_masks _) R443.groups
      R443.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R443.weights by decide +kernel]
        exact R443.endpoints_ok) (sorted_of_strict _ R443.strict)

theorem row444 : RowHistogram (V2K14MovingAffine03.part7[4]) := by
  let r := V2K14MovingAffine03.part7[4]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R444.groups R444.strict
  · rw [show r.sourceIndex = 475 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R444.tape R444.word (explicit_masks _) R444.groups
      R444.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R444.weights by decide +kernel]
        exact R444.endpoints_ok) (sorted_of_strict _ R444.strict)

theorem row445 : RowHistogram (V2K14MovingAffine03.part7[5]) := by
  let r := V2K14MovingAffine03.part7[5]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R445.groups R445.strict
  · rw [show r.sourceIndex = 476 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R445.tape R445.word (explicit_masks _) R445.groups
      R445.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R445.weights by decide +kernel]
        exact R445.endpoints_ok) (sorted_of_strict _ R445.strict)

theorem row446 : RowHistogram (V2K14MovingAffine03.part7[6]) := by
  let r := V2K14MovingAffine03.part7[6]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R446.groups R446.strict
  · rw [show r.sourceIndex = 477 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R446.tape R446.word (explicit_masks _) R446.groups
      R446.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R446.weights by decide +kernel]
        exact R446.endpoints_ok) (sorted_of_strict _ R446.strict)

theorem row447 : RowHistogram (V2K14MovingAffine03.part7[7]) := by
  let r := V2K14MovingAffine03.part7[7]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R447.groups R447.strict
  · rw [show r.sourceIndex = 478 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R447.tape R447.word (explicit_masks _) R447.groups
      R447.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R447.weights by decide +kernel]
        exact R447.endpoints_ok) (sorted_of_strict _ R447.strict)

theorem V2K14GroupRows055_covered : ∀ r ∈ V2K14MovingAffine03.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row440
  · exact row441
  · exact row442
  · exact row443
  · exact row444
  · exact row445
  · exact row446
  · exact row447

end DistinctCycleLengths.V2K14Moving.GroupChecks
