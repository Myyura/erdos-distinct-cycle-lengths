module
public import DistinctCycleLengths.V2K14MovingAffine03
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0488
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence0489
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence0490
public import DistinctCycleLengths.V2K14GroupEvidence0491
public import DistinctCycleLengths.V2K14GroupEvidence0492
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0493
public import DistinctCycleLengths.V2K14GroupEvidence0494
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence0495

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row488 : RowHistogram (V2K14MovingAffine03.part13[0]) := by
  let r := V2K14MovingAffine03.part13[0]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R488.groups R488.strict
  · rw [show r.sourceIndex = 519 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R488.tape R488.word (explicit_masks _) R488.groups
      R488.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R488.weights by decide +kernel]
        exact R488.endpoints_ok) (sorted_of_strict _ R488.strict)

theorem row489 : RowHistogram (V2K14MovingAffine03.part13[1]) := by
  let r := V2K14MovingAffine03.part13[1]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R489.groups R489.strict
  · rw [show r.sourceIndex = 520 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R489.tape R489.word (explicit_masks _) R489.groups
      R489.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R489.weights by decide +kernel]
        exact R489.endpoints_ok) (sorted_of_strict _ R489.strict)

theorem row490 : RowHistogram (V2K14MovingAffine03.part13[2]) := by
  let r := V2K14MovingAffine03.part13[2]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R490.groups R490.strict
  · rw [show r.sourceIndex = 521 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R490.tape R490.word (explicit_masks _) R490.groups
      R490.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R490.weights by decide +kernel]
        exact R490.endpoints_ok) (sorted_of_strict _ R490.strict)

theorem row491 : RowHistogram (V2K14MovingAffine03.part13[3]) := by
  let r := V2K14MovingAffine03.part13[3]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R491.groups R491.strict
  · rw [show r.sourceIndex = 522 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R491.tape R491.word (explicit_masks _) R491.groups
      R491.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R491.weights by decide +kernel]
        exact R491.endpoints_ok) (sorted_of_strict _ R491.strict)

theorem row492 : RowHistogram (V2K14MovingAffine03.part13[4]) := by
  let r := V2K14MovingAffine03.part13[4]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R492.groups R492.strict
  · rw [show r.sourceIndex = 523 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R492.tape R492.word (explicit_masks _) R492.groups
      R492.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R492.weights by decide +kernel]
        exact R492.endpoints_ok) (sorted_of_strict _ R492.strict)

theorem row493 : RowHistogram (V2K14MovingAffine03.part13[5]) := by
  let r := V2K14MovingAffine03.part13[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R493.groups R493.strict
  · rw [show r.sourceIndex = 524 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R493.tape R493.word (explicit_masks _) R493.groups
      R493.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R493.weights by decide +kernel]
        exact R493.endpoints_ok) (sorted_of_strict _ R493.strict)

theorem row494 : RowHistogram (V2K14MovingAffine03.part13[6]) := by
  let r := V2K14MovingAffine03.part13[6]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R494.groups R494.strict
  · rw [show r.sourceIndex = 525 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R494.tape R494.word (explicit_masks _) R494.groups
      R494.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R494.weights by decide +kernel]
        exact R494.endpoints_ok) (sorted_of_strict _ R494.strict)

theorem row495 : RowHistogram (V2K14MovingAffine03.part13[7]) := by
  let r := V2K14MovingAffine03.part13[7]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R495.groups R495.strict
  · rw [show r.sourceIndex = 526 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R495.tape R495.word (explicit_masks _) R495.groups
      R495.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R495.weights by decide +kernel]
        exact R495.endpoints_ok) (sorted_of_strict _ R495.strict)

theorem V2K14GroupRows061_covered : ∀ r ∈ V2K14MovingAffine03.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row488
  · exact row489
  · exact row490
  · exact row491
  · exact row492
  · exact row493
  · exact row494
  · exact row495

end DistinctCycleLengths.V2K14Moving.GroupChecks
