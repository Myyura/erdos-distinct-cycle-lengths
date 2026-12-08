module
public import DistinctCycleLengths.V2K14MovingAffine03
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0384
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0385
public import DistinctCycleLengths.V2K14GroupEvidence0386
public import DistinctCycleLengths.V2K14GroupEvidence0387
public import DistinctCycleLengths.V2K14GroupEvidence0388
public import DistinctCycleLengths.V2K14GroupEvidence0389
public import DistinctCycleLengths.V2K14GroupEvidence0390
public import DistinctCycleLengths.V2K14GroupEvidence0391

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row384 : RowHistogram (V2K14MovingAffine03.part0[0]) := by
  let r := V2K14MovingAffine03.part0[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R384.groups R384.strict
  · rw [show r.sourceIndex = 415 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R384.tape R384.word (explicit_masks _) R384.groups
      R384.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R384.weights by decide +kernel]
        exact R384.endpoints_ok) (sorted_of_strict _ R384.strict)

theorem row385 : RowHistogram (V2K14MovingAffine03.part0[1]) := by
  let r := V2K14MovingAffine03.part0[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R385.groups R385.strict
  · rw [show r.sourceIndex = 416 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R385.tape R385.word (explicit_masks _) R385.groups
      R385.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R385.weights by decide +kernel]
        exact R385.endpoints_ok) (sorted_of_strict _ R385.strict)

theorem row386 : RowHistogram (V2K14MovingAffine03.part0[2]) := by
  let r := V2K14MovingAffine03.part0[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R386.groups R386.strict
  · rw [show r.sourceIndex = 417 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R386.tape R386.word (explicit_masks _) R386.groups
      R386.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R386.weights by decide +kernel]
        exact R386.endpoints_ok) (sorted_of_strict _ R386.strict)

theorem row387 : RowHistogram (V2K14MovingAffine03.part0[3]) := by
  let r := V2K14MovingAffine03.part0[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R387.groups R387.strict
  · rw [show r.sourceIndex = 418 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R387.tape R387.word (explicit_masks _) R387.groups
      R387.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R387.weights by decide +kernel]
        exact R387.endpoints_ok) (sorted_of_strict _ R387.strict)

theorem row388 : RowHistogram (V2K14MovingAffine03.part0[4]) := by
  let r := V2K14MovingAffine03.part0[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R388.groups R388.strict
  · rw [show r.sourceIndex = 419 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R388.tape R388.word (explicit_masks _) R388.groups
      R388.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R388.weights by decide +kernel]
        exact R388.endpoints_ok) (sorted_of_strict _ R388.strict)

theorem row389 : RowHistogram (V2K14MovingAffine03.part0[5]) := by
  let r := V2K14MovingAffine03.part0[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R389.groups R389.strict
  · rw [show r.sourceIndex = 420 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R389.tape R389.word (explicit_masks _) R389.groups
      R389.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R389.weights by decide +kernel]
        exact R389.endpoints_ok) (sorted_of_strict _ R389.strict)

theorem row390 : RowHistogram (V2K14MovingAffine03.part0[6]) := by
  let r := V2K14MovingAffine03.part0[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R390.groups R390.strict
  · rw [show r.sourceIndex = 421 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R390.tape R390.word (explicit_masks _) R390.groups
      R390.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R390.weights by decide +kernel]
        exact R390.endpoints_ok) (sorted_of_strict _ R390.strict)

theorem row391 : RowHistogram (V2K14MovingAffine03.part0[7]) := by
  let r := V2K14MovingAffine03.part0[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R391.groups R391.strict
  · rw [show r.sourceIndex = 422 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R391.tape R391.word (explicit_masks _) R391.groups
      R391.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R391.weights by decide +kernel]
        exact R391.endpoints_ok) (sorted_of_strict _ R391.strict)

theorem V2K14GroupRows048_covered : ∀ r ∈ V2K14MovingAffine03.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row384
  · exact row385
  · exact row386
  · exact row387
  · exact row388
  · exact row389
  · exact row390
  · exact row391

end DistinctCycleLengths.V2K14Moving.GroupChecks
