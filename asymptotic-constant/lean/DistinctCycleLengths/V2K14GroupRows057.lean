module
public import DistinctCycleLengths.V2K14MovingAffine03
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0456
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0457
public import DistinctCycleLengths.V2K14GroupEvidence0458
public import DistinctCycleLengths.V2K14GroupEvidence0459
public import DistinctCycleLengths.V2K14GroupEvidence0460
public import DistinctCycleLengths.V2K14GroupEvidence0461
public import DistinctCycleLengths.V2K14GroupEvidence0462
public import DistinctCycleLengths.V2K14GroupEvidence0463
public import DistinctCycleLengths.V2K14Shape18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row456 : RowHistogram (V2K14MovingAffine03.part9[0]) := by
  let r := V2K14MovingAffine03.part9[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R456.groups R456.strict
  · rw [show r.sourceIndex = 487 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R456.tape R456.word (explicit_masks _) R456.groups
      R456.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R456.weights by decide +kernel]
        exact R456.endpoints_ok) (sorted_of_strict _ R456.strict)

theorem row457 : RowHistogram (V2K14MovingAffine03.part9[1]) := by
  let r := V2K14MovingAffine03.part9[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R457.groups R457.strict
  · rw [show r.sourceIndex = 488 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R457.tape R457.word (explicit_masks _) R457.groups
      R457.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R457.weights by decide +kernel]
        exact R457.endpoints_ok) (sorted_of_strict _ R457.strict)

theorem row458 : RowHistogram (V2K14MovingAffine03.part9[2]) := by
  let r := V2K14MovingAffine03.part9[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R458.groups R458.strict
  · rw [show r.sourceIndex = 489 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R458.tape R458.word (explicit_masks _) R458.groups
      R458.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R458.weights by decide +kernel]
        exact R458.endpoints_ok) (sorted_of_strict _ R458.strict)

theorem row459 : RowHistogram (V2K14MovingAffine03.part9[3]) := by
  let r := V2K14MovingAffine03.part9[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R459.groups R459.strict
  · rw [show r.sourceIndex = 490 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R459.tape R459.word (explicit_masks _) R459.groups
      R459.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R459.weights by decide +kernel]
        exact R459.endpoints_ok) (sorted_of_strict _ R459.strict)

theorem row460 : RowHistogram (V2K14MovingAffine03.part9[4]) := by
  let r := V2K14MovingAffine03.part9[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R460.groups R460.strict
  · rw [show r.sourceIndex = 491 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R460.tape R460.word (explicit_masks _) R460.groups
      R460.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R460.weights by decide +kernel]
        exact R460.endpoints_ok) (sorted_of_strict _ R460.strict)

theorem row461 : RowHistogram (V2K14MovingAffine03.part9[5]) := by
  let r := V2K14MovingAffine03.part9[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R461.groups R461.strict
  · rw [show r.sourceIndex = 492 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R461.tape R461.word (explicit_masks _) R461.groups
      R461.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R461.weights by decide +kernel]
        exact R461.endpoints_ok) (sorted_of_strict _ R461.strict)

theorem row462 : RowHistogram (V2K14MovingAffine03.part9[6]) := by
  let r := V2K14MovingAffine03.part9[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R462.groups R462.strict
  · rw [show r.sourceIndex = 493 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R462.tape R462.word (explicit_masks _) R462.groups
      R462.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R462.weights by decide +kernel]
        exact R462.endpoints_ok) (sorted_of_strict _ R462.strict)

theorem row463 : RowHistogram (V2K14MovingAffine03.part9[7]) := by
  let r := V2K14MovingAffine03.part9[7]
  let s := Spectra.shape72
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R463.groups R463.strict
  · rw [show r.sourceIndex = 494 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R463.tape R463.word (explicit_masks _) R463.groups
      R463.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R463.weights by decide +kernel]
        exact R463.endpoints_ok) (sorted_of_strict _ R463.strict)

theorem V2K14GroupRows057_covered : ∀ r ∈ V2K14MovingAffine03.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row456
  · exact row457
  · exact row458
  · exact row459
  · exact row460
  · exact row461
  · exact row462
  · exact row463

end DistinctCycleLengths.V2K14Moving.GroupChecks
