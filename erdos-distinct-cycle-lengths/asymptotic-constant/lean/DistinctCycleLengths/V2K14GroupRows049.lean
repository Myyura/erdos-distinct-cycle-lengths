module
public import DistinctCycleLengths.V2K14MovingAffine03
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0392
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0393
public import DistinctCycleLengths.V2K14GroupEvidence0394
public import DistinctCycleLengths.V2K14GroupEvidence0395
public import DistinctCycleLengths.V2K14GroupEvidence0396
public import DistinctCycleLengths.V2K14GroupEvidence0397
public import DistinctCycleLengths.V2K14Shape19
public import DistinctCycleLengths.V2K14GroupEvidence0398
public import DistinctCycleLengths.V2K14GroupEvidence0399

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row392 : RowHistogram (V2K14MovingAffine03.part1[0]) := by
  let r := V2K14MovingAffine03.part1[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R392.groups R392.strict
  · rw [show r.sourceIndex = 423 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R392.tape R392.word (explicit_masks _) R392.groups
      R392.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R392.weights by decide +kernel]
        exact R392.endpoints_ok) (sorted_of_strict _ R392.strict)

theorem row393 : RowHistogram (V2K14MovingAffine03.part1[1]) := by
  let r := V2K14MovingAffine03.part1[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R393.groups R393.strict
  · rw [show r.sourceIndex = 424 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R393.tape R393.word (explicit_masks _) R393.groups
      R393.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R393.weights by decide +kernel]
        exact R393.endpoints_ok) (sorted_of_strict _ R393.strict)

theorem row394 : RowHistogram (V2K14MovingAffine03.part1[2]) := by
  let r := V2K14MovingAffine03.part1[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R394.groups R394.strict
  · rw [show r.sourceIndex = 425 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R394.tape R394.word (explicit_masks _) R394.groups
      R394.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R394.weights by decide +kernel]
        exact R394.endpoints_ok) (sorted_of_strict _ R394.strict)

theorem row395 : RowHistogram (V2K14MovingAffine03.part1[3]) := by
  let r := V2K14MovingAffine03.part1[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R395.groups R395.strict
  · rw [show r.sourceIndex = 426 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R395.tape R395.word (explicit_masks _) R395.groups
      R395.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R395.weights by decide +kernel]
        exact R395.endpoints_ok) (sorted_of_strict _ R395.strict)

theorem row396 : RowHistogram (V2K14MovingAffine03.part1[4]) := by
  let r := V2K14MovingAffine03.part1[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R396.groups R396.strict
  · rw [show r.sourceIndex = 427 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R396.tape R396.word (explicit_masks _) R396.groups
      R396.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R396.weights by decide +kernel]
        exact R396.endpoints_ok) (sorted_of_strict _ R396.strict)

theorem row397 : RowHistogram (V2K14MovingAffine03.part1[5]) := by
  let r := V2K14MovingAffine03.part1[5]
  let s := Spectra.shape77
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R397.groups R397.strict
  · rw [show r.sourceIndex = 428 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R397.tape R397.word (explicit_masks _) R397.groups
      R397.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R397.weights by decide +kernel]
        exact R397.endpoints_ok) (sorted_of_strict _ R397.strict)

theorem row398 : RowHistogram (V2K14MovingAffine03.part1[6]) := by
  let r := V2K14MovingAffine03.part1[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R398.groups R398.strict
  · rw [show r.sourceIndex = 429 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R398.tape R398.word (explicit_masks _) R398.groups
      R398.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R398.weights by decide +kernel]
        exact R398.endpoints_ok) (sorted_of_strict _ R398.strict)

theorem row399 : RowHistogram (V2K14MovingAffine03.part1[7]) := by
  let r := V2K14MovingAffine03.part1[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R399.groups R399.strict
  · rw [show r.sourceIndex = 430 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R399.tape R399.word (explicit_masks _) R399.groups
      R399.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R399.weights by decide +kernel]
        exact R399.endpoints_ok) (sorted_of_strict _ R399.strict)

theorem V2K14GroupRows049_covered : ∀ r ∈ V2K14MovingAffine03.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row392
  · exact row393
  · exact row394
  · exact row395
  · exact row396
  · exact row397
  · exact row398
  · exact row399

end DistinctCycleLengths.V2K14Moving.GroupChecks
