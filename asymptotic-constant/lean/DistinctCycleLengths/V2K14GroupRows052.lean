module
public import DistinctCycleLengths.V2K14MovingAffine03
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0416
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0417
public import DistinctCycleLengths.V2K14GroupEvidence0418
public import DistinctCycleLengths.V2K14GroupEvidence0419
public import DistinctCycleLengths.V2K14GroupEvidence0420
public import DistinctCycleLengths.V2K14GroupEvidence0421
public import DistinctCycleLengths.V2K14GroupEvidence0422
public import DistinctCycleLengths.V2K14GroupEvidence0423

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row416 : RowHistogram (V2K14MovingAffine03.part4[0]) := by
  let r := V2K14MovingAffine03.part4[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R416.groups R416.strict
  · rw [show r.sourceIndex = 447 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R416.tape R416.word (explicit_masks _) R416.groups
      R416.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R416.weights by decide +kernel]
        exact R416.endpoints_ok) (sorted_of_strict _ R416.strict)

theorem row417 : RowHistogram (V2K14MovingAffine03.part4[1]) := by
  let r := V2K14MovingAffine03.part4[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R417.groups R417.strict
  · rw [show r.sourceIndex = 448 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R417.tape R417.word (explicit_masks _) R417.groups
      R417.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R417.weights by decide +kernel]
        exact R417.endpoints_ok) (sorted_of_strict _ R417.strict)

theorem row418 : RowHistogram (V2K14MovingAffine03.part4[2]) := by
  let r := V2K14MovingAffine03.part4[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R418.groups R418.strict
  · rw [show r.sourceIndex = 449 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R418.tape R418.word (explicit_masks _) R418.groups
      R418.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R418.weights by decide +kernel]
        exact R418.endpoints_ok) (sorted_of_strict _ R418.strict)

theorem row419 : RowHistogram (V2K14MovingAffine03.part4[3]) := by
  let r := V2K14MovingAffine03.part4[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R419.groups R419.strict
  · rw [show r.sourceIndex = 450 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R419.tape R419.word (explicit_masks _) R419.groups
      R419.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R419.weights by decide +kernel]
        exact R419.endpoints_ok) (sorted_of_strict _ R419.strict)

theorem row420 : RowHistogram (V2K14MovingAffine03.part4[4]) := by
  let r := V2K14MovingAffine03.part4[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R420.groups R420.strict
  · rw [show r.sourceIndex = 451 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R420.tape R420.word (explicit_masks _) R420.groups
      R420.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R420.weights by decide +kernel]
        exact R420.endpoints_ok) (sorted_of_strict _ R420.strict)

theorem row421 : RowHistogram (V2K14MovingAffine03.part4[5]) := by
  let r := V2K14MovingAffine03.part4[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R421.groups R421.strict
  · rw [show r.sourceIndex = 452 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R421.tape R421.word (explicit_masks _) R421.groups
      R421.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R421.weights by decide +kernel]
        exact R421.endpoints_ok) (sorted_of_strict _ R421.strict)

theorem row422 : RowHistogram (V2K14MovingAffine03.part4[6]) := by
  let r := V2K14MovingAffine03.part4[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R422.groups R422.strict
  · rw [show r.sourceIndex = 453 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R422.tape R422.word (explicit_masks _) R422.groups
      R422.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R422.weights by decide +kernel]
        exact R422.endpoints_ok) (sorted_of_strict _ R422.strict)

theorem row423 : RowHistogram (V2K14MovingAffine03.part4[7]) := by
  let r := V2K14MovingAffine03.part4[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R423.groups R423.strict
  · rw [show r.sourceIndex = 454 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R423.tape R423.word (explicit_masks _) R423.groups
      R423.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R423.weights by decide +kernel]
        exact R423.endpoints_ok) (sorted_of_strict _ R423.strict)

theorem V2K14GroupRows052_covered : ∀ r ∈ V2K14MovingAffine03.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row416
  · exact row417
  · exact row418
  · exact row419
  · exact row420
  · exact row421
  · exact row422
  · exact row423

end DistinctCycleLengths.V2K14Moving.GroupChecks
