module
public import DistinctCycleLengths.V2K14MovingAffine03
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0400
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0401
public import DistinctCycleLengths.V2K14GroupEvidence0402
public import DistinctCycleLengths.V2K14GroupEvidence0403
public import DistinctCycleLengths.V2K14GroupEvidence0404
public import DistinctCycleLengths.V2K14GroupEvidence0405
public import DistinctCycleLengths.V2K14GroupEvidence0406
public import DistinctCycleLengths.V2K14GroupEvidence0407

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row400 : RowHistogram (V2K14MovingAffine03.part2[0]) := by
  let r := V2K14MovingAffine03.part2[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R400.groups R400.strict
  · rw [show r.sourceIndex = 431 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R400.tape R400.word (explicit_masks _) R400.groups
      R400.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R400.weights by decide +kernel]
        exact R400.endpoints_ok) (sorted_of_strict _ R400.strict)

theorem row401 : RowHistogram (V2K14MovingAffine03.part2[1]) := by
  let r := V2K14MovingAffine03.part2[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R401.groups R401.strict
  · rw [show r.sourceIndex = 432 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R401.tape R401.word (explicit_masks _) R401.groups
      R401.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R401.weights by decide +kernel]
        exact R401.endpoints_ok) (sorted_of_strict _ R401.strict)

theorem row402 : RowHistogram (V2K14MovingAffine03.part2[2]) := by
  let r := V2K14MovingAffine03.part2[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R402.groups R402.strict
  · rw [show r.sourceIndex = 433 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R402.tape R402.word (explicit_masks _) R402.groups
      R402.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R402.weights by decide +kernel]
        exact R402.endpoints_ok) (sorted_of_strict _ R402.strict)

theorem row403 : RowHistogram (V2K14MovingAffine03.part2[3]) := by
  let r := V2K14MovingAffine03.part2[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R403.groups R403.strict
  · rw [show r.sourceIndex = 434 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R403.tape R403.word (explicit_masks _) R403.groups
      R403.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R403.weights by decide +kernel]
        exact R403.endpoints_ok) (sorted_of_strict _ R403.strict)

theorem row404 : RowHistogram (V2K14MovingAffine03.part2[4]) := by
  let r := V2K14MovingAffine03.part2[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R404.groups R404.strict
  · rw [show r.sourceIndex = 435 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R404.tape R404.word (explicit_masks _) R404.groups
      R404.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R404.weights by decide +kernel]
        exact R404.endpoints_ok) (sorted_of_strict _ R404.strict)

theorem row405 : RowHistogram (V2K14MovingAffine03.part2[5]) := by
  let r := V2K14MovingAffine03.part2[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R405.groups R405.strict
  · rw [show r.sourceIndex = 436 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R405.tape R405.word (explicit_masks _) R405.groups
      R405.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R405.weights by decide +kernel]
        exact R405.endpoints_ok) (sorted_of_strict _ R405.strict)

theorem row406 : RowHistogram (V2K14MovingAffine03.part2[6]) := by
  let r := V2K14MovingAffine03.part2[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R406.groups R406.strict
  · rw [show r.sourceIndex = 437 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R406.tape R406.word (explicit_masks _) R406.groups
      R406.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R406.weights by decide +kernel]
        exact R406.endpoints_ok) (sorted_of_strict _ R406.strict)

theorem row407 : RowHistogram (V2K14MovingAffine03.part2[7]) := by
  let r := V2K14MovingAffine03.part2[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R407.groups R407.strict
  · rw [show r.sourceIndex = 438 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R407.tape R407.word (explicit_masks _) R407.groups
      R407.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R407.weights by decide +kernel]
        exact R407.endpoints_ok) (sorted_of_strict _ R407.strict)

theorem V2K14GroupRows050_covered : ∀ r ∈ V2K14MovingAffine03.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row400
  · exact row401
  · exact row402
  · exact row403
  · exact row404
  · exact row405
  · exact row406
  · exact row407

end DistinctCycleLengths.V2K14Moving.GroupChecks
