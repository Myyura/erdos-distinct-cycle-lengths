module
public import DistinctCycleLengths.V2K14MovingAffine02
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0336
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0337
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence0338
public import DistinctCycleLengths.V2K14GroupEvidence0339
public import DistinctCycleLengths.V2K14GroupEvidence0340
public import DistinctCycleLengths.V2K14GroupEvidence0341
public import DistinctCycleLengths.V2K14GroupEvidence0342
public import DistinctCycleLengths.V2K14GroupEvidence0343

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row336 : RowHistogram (V2K14MovingAffine02.part10[0]) := by
  let r := V2K14MovingAffine02.part10[0]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R336.groups R336.strict
  · rw [show r.sourceIndex = 367 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R336.tape R336.word (explicit_masks _) R336.groups
      R336.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R336.weights by decide +kernel]
        exact R336.endpoints_ok) (sorted_of_strict _ R336.strict)

theorem row337 : RowHistogram (V2K14MovingAffine02.part10[1]) := by
  let r := V2K14MovingAffine02.part10[1]
  let s := Spectra.shape5
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R337.groups R337.strict
  · rw [show r.sourceIndex = 368 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R337.tape R337.word (explicit_masks _) R337.groups
      R337.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R337.weights by decide +kernel]
        exact R337.endpoints_ok) (sorted_of_strict _ R337.strict)

theorem row338 : RowHistogram (V2K14MovingAffine02.part10[2]) := by
  let r := V2K14MovingAffine02.part10[2]
  let s := Spectra.shape3
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R338.groups R338.strict
  · rw [show r.sourceIndex = 369 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R338.tape R338.word (explicit_masks _) R338.groups
      R338.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R338.weights by decide +kernel]
        exact R338.endpoints_ok) (sorted_of_strict _ R338.strict)

theorem row339 : RowHistogram (V2K14MovingAffine02.part10[3]) := by
  let r := V2K14MovingAffine02.part10[3]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R339.groups R339.strict
  · rw [show r.sourceIndex = 370 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R339.tape R339.word (explicit_masks _) R339.groups
      R339.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R339.weights by decide +kernel]
        exact R339.endpoints_ok) (sorted_of_strict _ R339.strict)

theorem row340 : RowHistogram (V2K14MovingAffine02.part10[4]) := by
  let r := V2K14MovingAffine02.part10[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R340.groups R340.strict
  · rw [show r.sourceIndex = 371 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R340.tape R340.word (explicit_masks _) R340.groups
      R340.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R340.weights by decide +kernel]
        exact R340.endpoints_ok) (sorted_of_strict _ R340.strict)

theorem row341 : RowHistogram (V2K14MovingAffine02.part10[5]) := by
  let r := V2K14MovingAffine02.part10[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R341.groups R341.strict
  · rw [show r.sourceIndex = 372 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R341.tape R341.word (explicit_masks _) R341.groups
      R341.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R341.weights by decide +kernel]
        exact R341.endpoints_ok) (sorted_of_strict _ R341.strict)

theorem row342 : RowHistogram (V2K14MovingAffine02.part10[6]) := by
  let r := V2K14MovingAffine02.part10[6]
  let s := Spectra.shape3
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R342.groups R342.strict
  · rw [show r.sourceIndex = 373 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R342.tape R342.word (explicit_masks _) R342.groups
      R342.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R342.weights by decide +kernel]
        exact R342.endpoints_ok) (sorted_of_strict _ R342.strict)

theorem row343 : RowHistogram (V2K14MovingAffine02.part10[7]) := by
  let r := V2K14MovingAffine02.part10[7]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R343.groups R343.strict
  · rw [show r.sourceIndex = 374 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R343.tape R343.word (explicit_masks _) R343.groups
      R343.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R343.weights by decide +kernel]
        exact R343.endpoints_ok) (sorted_of_strict _ R343.strict)

theorem V2K14GroupRows042_covered : ∀ r ∈ V2K14MovingAffine02.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row336
  · exact row337
  · exact row338
  · exact row339
  · exact row340
  · exact row341
  · exact row342
  · exact row343

end DistinctCycleLengths.V2K14Moving.GroupChecks
