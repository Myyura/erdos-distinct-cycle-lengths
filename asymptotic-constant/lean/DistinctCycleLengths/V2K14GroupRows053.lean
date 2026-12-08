module
public import DistinctCycleLengths.V2K14MovingAffine03
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0424
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0425
public import DistinctCycleLengths.V2K14GroupEvidence0426
public import DistinctCycleLengths.V2K14GroupEvidence0427
public import DistinctCycleLengths.V2K14GroupEvidence0428
public import DistinctCycleLengths.V2K14GroupEvidence0429
public import DistinctCycleLengths.V2K14GroupEvidence0430
public import DistinctCycleLengths.V2K14GroupEvidence0431

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row424 : RowHistogram (V2K14MovingAffine03.part5[0]) := by
  let r := V2K14MovingAffine03.part5[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R424.groups R424.strict
  · rw [show r.sourceIndex = 455 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R424.tape R424.word (explicit_masks _) R424.groups
      R424.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R424.weights by decide +kernel]
        exact R424.endpoints_ok) (sorted_of_strict _ R424.strict)

theorem row425 : RowHistogram (V2K14MovingAffine03.part5[1]) := by
  let r := V2K14MovingAffine03.part5[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R425.groups R425.strict
  · rw [show r.sourceIndex = 456 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R425.tape R425.word (explicit_masks _) R425.groups
      R425.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R425.weights by decide +kernel]
        exact R425.endpoints_ok) (sorted_of_strict _ R425.strict)

theorem row426 : RowHistogram (V2K14MovingAffine03.part5[2]) := by
  let r := V2K14MovingAffine03.part5[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R426.groups R426.strict
  · rw [show r.sourceIndex = 457 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R426.tape R426.word (explicit_masks _) R426.groups
      R426.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R426.weights by decide +kernel]
        exact R426.endpoints_ok) (sorted_of_strict _ R426.strict)

theorem row427 : RowHistogram (V2K14MovingAffine03.part5[3]) := by
  let r := V2K14MovingAffine03.part5[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R427.groups R427.strict
  · rw [show r.sourceIndex = 458 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R427.tape R427.word (explicit_masks _) R427.groups
      R427.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R427.weights by decide +kernel]
        exact R427.endpoints_ok) (sorted_of_strict _ R427.strict)

theorem row428 : RowHistogram (V2K14MovingAffine03.part5[4]) := by
  let r := V2K14MovingAffine03.part5[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R428.groups R428.strict
  · rw [show r.sourceIndex = 459 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R428.tape R428.word (explicit_masks _) R428.groups
      R428.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R428.weights by decide +kernel]
        exact R428.endpoints_ok) (sorted_of_strict _ R428.strict)

theorem row429 : RowHistogram (V2K14MovingAffine03.part5[5]) := by
  let r := V2K14MovingAffine03.part5[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R429.groups R429.strict
  · rw [show r.sourceIndex = 460 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R429.tape R429.word (explicit_masks _) R429.groups
      R429.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R429.weights by decide +kernel]
        exact R429.endpoints_ok) (sorted_of_strict _ R429.strict)

theorem row430 : RowHistogram (V2K14MovingAffine03.part5[6]) := by
  let r := V2K14MovingAffine03.part5[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R430.groups R430.strict
  · rw [show r.sourceIndex = 461 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R430.tape R430.word (explicit_masks _) R430.groups
      R430.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R430.weights by decide +kernel]
        exact R430.endpoints_ok) (sorted_of_strict _ R430.strict)

theorem row431 : RowHistogram (V2K14MovingAffine03.part5[7]) := by
  let r := V2K14MovingAffine03.part5[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R431.groups R431.strict
  · rw [show r.sourceIndex = 462 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R431.tape R431.word (explicit_masks _) R431.groups
      R431.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R431.weights by decide +kernel]
        exact R431.endpoints_ok) (sorted_of_strict _ R431.strict)

theorem V2K14GroupRows053_covered : ∀ r ∈ V2K14MovingAffine03.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row424
  · exact row425
  · exact row426
  · exact row427
  · exact row428
  · exact row429
  · exact row430
  · exact row431

end DistinctCycleLengths.V2K14Moving.GroupChecks
