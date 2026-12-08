module
public import DistinctCycleLengths.V2K14MovingAffine03
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0432
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0433
public import DistinctCycleLengths.V2K14GroupEvidence0434
public import DistinctCycleLengths.V2K14GroupEvidence0435
public import DistinctCycleLengths.V2K14GroupEvidence0436
public import DistinctCycleLengths.V2K14GroupEvidence0437
public import DistinctCycleLengths.V2K14GroupEvidence0438
public import DistinctCycleLengths.V2K14GroupEvidence0439

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row432 : RowHistogram (V2K14MovingAffine03.part6[0]) := by
  let r := V2K14MovingAffine03.part6[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R432.groups R432.strict
  · rw [show r.sourceIndex = 463 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R432.tape R432.word (explicit_masks _) R432.groups
      R432.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R432.weights by decide +kernel]
        exact R432.endpoints_ok) (sorted_of_strict _ R432.strict)

theorem row433 : RowHistogram (V2K14MovingAffine03.part6[1]) := by
  let r := V2K14MovingAffine03.part6[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R433.groups R433.strict
  · rw [show r.sourceIndex = 464 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R433.tape R433.word (explicit_masks _) R433.groups
      R433.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R433.weights by decide +kernel]
        exact R433.endpoints_ok) (sorted_of_strict _ R433.strict)

theorem row434 : RowHistogram (V2K14MovingAffine03.part6[2]) := by
  let r := V2K14MovingAffine03.part6[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R434.groups R434.strict
  · rw [show r.sourceIndex = 465 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R434.tape R434.word (explicit_masks _) R434.groups
      R434.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R434.weights by decide +kernel]
        exact R434.endpoints_ok) (sorted_of_strict _ R434.strict)

theorem row435 : RowHistogram (V2K14MovingAffine03.part6[3]) := by
  let r := V2K14MovingAffine03.part6[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R435.groups R435.strict
  · rw [show r.sourceIndex = 466 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R435.tape R435.word (explicit_masks _) R435.groups
      R435.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R435.weights by decide +kernel]
        exact R435.endpoints_ok) (sorted_of_strict _ R435.strict)

theorem row436 : RowHistogram (V2K14MovingAffine03.part6[4]) := by
  let r := V2K14MovingAffine03.part6[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R436.groups R436.strict
  · rw [show r.sourceIndex = 467 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R436.tape R436.word (explicit_masks _) R436.groups
      R436.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R436.weights by decide +kernel]
        exact R436.endpoints_ok) (sorted_of_strict _ R436.strict)

theorem row437 : RowHistogram (V2K14MovingAffine03.part6[5]) := by
  let r := V2K14MovingAffine03.part6[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R437.groups R437.strict
  · rw [show r.sourceIndex = 468 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R437.tape R437.word (explicit_masks _) R437.groups
      R437.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R437.weights by decide +kernel]
        exact R437.endpoints_ok) (sorted_of_strict _ R437.strict)

theorem row438 : RowHistogram (V2K14MovingAffine03.part6[6]) := by
  let r := V2K14MovingAffine03.part6[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R438.groups R438.strict
  · rw [show r.sourceIndex = 469 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R438.tape R438.word (explicit_masks _) R438.groups
      R438.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R438.weights by decide +kernel]
        exact R438.endpoints_ok) (sorted_of_strict _ R438.strict)

theorem row439 : RowHistogram (V2K14MovingAffine03.part6[7]) := by
  let r := V2K14MovingAffine03.part6[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R439.groups R439.strict
  · rw [show r.sourceIndex = 470 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R439.tape R439.word (explicit_masks _) R439.groups
      R439.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R439.weights by decide +kernel]
        exact R439.endpoints_ok) (sorted_of_strict _ R439.strict)

theorem V2K14GroupRows054_covered : ∀ r ∈ V2K14MovingAffine03.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row432
  · exact row433
  · exact row434
  · exact row435
  · exact row436
  · exact row437
  · exact row438
  · exact row439

end DistinctCycleLengths.V2K14Moving.GroupChecks
