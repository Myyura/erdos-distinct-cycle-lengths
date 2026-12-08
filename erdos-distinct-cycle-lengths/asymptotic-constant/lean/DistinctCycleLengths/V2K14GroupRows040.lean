module
public import DistinctCycleLengths.V2K14MovingAffine02
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0320
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0321
public import DistinctCycleLengths.V2K14GroupEvidence0322
public import DistinctCycleLengths.V2K14GroupEvidence0323
public import DistinctCycleLengths.V2K14GroupEvidence0324
public import DistinctCycleLengths.V2K14GroupEvidence0325
public import DistinctCycleLengths.V2K14GroupEvidence0326
public import DistinctCycleLengths.V2K14GroupEvidence0327

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row320 : RowHistogram (V2K14MovingAffine02.part8[0]) := by
  let r := V2K14MovingAffine02.part8[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R320.groups R320.strict
  · rw [show r.sourceIndex = 351 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R320.tape R320.word (explicit_masks _) R320.groups
      R320.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R320.weights by decide +kernel]
        exact R320.endpoints_ok) (sorted_of_strict _ R320.strict)

theorem row321 : RowHistogram (V2K14MovingAffine02.part8[1]) := by
  let r := V2K14MovingAffine02.part8[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R321.groups R321.strict
  · rw [show r.sourceIndex = 352 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R321.tape R321.word (explicit_masks _) R321.groups
      R321.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R321.weights by decide +kernel]
        exact R321.endpoints_ok) (sorted_of_strict _ R321.strict)

theorem row322 : RowHistogram (V2K14MovingAffine02.part8[2]) := by
  let r := V2K14MovingAffine02.part8[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R322.groups R322.strict
  · rw [show r.sourceIndex = 353 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R322.tape R322.word (explicit_masks _) R322.groups
      R322.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R322.weights by decide +kernel]
        exact R322.endpoints_ok) (sorted_of_strict _ R322.strict)

theorem row323 : RowHistogram (V2K14MovingAffine02.part8[3]) := by
  let r := V2K14MovingAffine02.part8[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R323.groups R323.strict
  · rw [show r.sourceIndex = 354 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R323.tape R323.word (explicit_masks _) R323.groups
      R323.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R323.weights by decide +kernel]
        exact R323.endpoints_ok) (sorted_of_strict _ R323.strict)

theorem row324 : RowHistogram (V2K14MovingAffine02.part8[4]) := by
  let r := V2K14MovingAffine02.part8[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R324.groups R324.strict
  · rw [show r.sourceIndex = 355 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R324.tape R324.word (explicit_masks _) R324.groups
      R324.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R324.weights by decide +kernel]
        exact R324.endpoints_ok) (sorted_of_strict _ R324.strict)

theorem row325 : RowHistogram (V2K14MovingAffine02.part8[5]) := by
  let r := V2K14MovingAffine02.part8[5]
  let s := Spectra.shape3
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R325.groups R325.strict
  · rw [show r.sourceIndex = 356 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R325.tape R325.word (explicit_masks _) R325.groups
      R325.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R325.weights by decide +kernel]
        exact R325.endpoints_ok) (sorted_of_strict _ R325.strict)

theorem row326 : RowHistogram (V2K14MovingAffine02.part8[6]) := by
  let r := V2K14MovingAffine02.part8[6]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R326.groups R326.strict
  · rw [show r.sourceIndex = 357 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R326.tape R326.word (explicit_masks _) R326.groups
      R326.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R326.weights by decide +kernel]
        exact R326.endpoints_ok) (sorted_of_strict _ R326.strict)

theorem row327 : RowHistogram (V2K14MovingAffine02.part8[7]) := by
  let r := V2K14MovingAffine02.part8[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R327.groups R327.strict
  · rw [show r.sourceIndex = 358 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R327.tape R327.word (explicit_masks _) R327.groups
      R327.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R327.weights by decide +kernel]
        exact R327.endpoints_ok) (sorted_of_strict _ R327.strict)

theorem V2K14GroupRows040_covered : ∀ r ∈ V2K14MovingAffine02.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row320
  · exact row321
  · exact row322
  · exact row323
  · exact row324
  · exact row325
  · exact row326
  · exact row327

end DistinctCycleLengths.V2K14Moving.GroupChecks
