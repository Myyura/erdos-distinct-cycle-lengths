module
public import DistinctCycleLengths.V2K14MovingAffine02
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0368
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence0369
public import DistinctCycleLengths.V2K14GroupEvidence0370
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0371
public import DistinctCycleLengths.V2K14GroupEvidence0372
public import DistinctCycleLengths.V2K14GroupEvidence0373
public import DistinctCycleLengths.V2K14GroupEvidence0374
public import DistinctCycleLengths.V2K14GroupEvidence0375

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row368 : RowHistogram (V2K14MovingAffine02.part14[0]) := by
  let r := V2K14MovingAffine02.part14[0]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R368.groups R368.strict
  · rw [show r.sourceIndex = 399 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R368.tape R368.word (explicit_masks _) R368.groups
      R368.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R368.weights by decide +kernel]
        exact R368.endpoints_ok) (sorted_of_strict _ R368.strict)

theorem row369 : RowHistogram (V2K14MovingAffine02.part14[1]) := by
  let r := V2K14MovingAffine02.part14[1]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R369.groups R369.strict
  · rw [show r.sourceIndex = 400 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R369.tape R369.word (explicit_masks _) R369.groups
      R369.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R369.weights by decide +kernel]
        exact R369.endpoints_ok) (sorted_of_strict _ R369.strict)

theorem row370 : RowHistogram (V2K14MovingAffine02.part14[2]) := by
  let r := V2K14MovingAffine02.part14[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R370.groups R370.strict
  · rw [show r.sourceIndex = 401 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R370.tape R370.word (explicit_masks _) R370.groups
      R370.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R370.weights by decide +kernel]
        exact R370.endpoints_ok) (sorted_of_strict _ R370.strict)

theorem row371 : RowHistogram (V2K14MovingAffine02.part14[3]) := by
  let r := V2K14MovingAffine02.part14[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R371.groups R371.strict
  · rw [show r.sourceIndex = 402 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R371.tape R371.word (explicit_masks _) R371.groups
      R371.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R371.weights by decide +kernel]
        exact R371.endpoints_ok) (sorted_of_strict _ R371.strict)

theorem row372 : RowHistogram (V2K14MovingAffine02.part14[4]) := by
  let r := V2K14MovingAffine02.part14[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R372.groups R372.strict
  · rw [show r.sourceIndex = 403 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R372.tape R372.word (explicit_masks _) R372.groups
      R372.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R372.weights by decide +kernel]
        exact R372.endpoints_ok) (sorted_of_strict _ R372.strict)

theorem row373 : RowHistogram (V2K14MovingAffine02.part14[5]) := by
  let r := V2K14MovingAffine02.part14[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R373.groups R373.strict
  · rw [show r.sourceIndex = 404 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R373.tape R373.word (explicit_masks _) R373.groups
      R373.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R373.weights by decide +kernel]
        exact R373.endpoints_ok) (sorted_of_strict _ R373.strict)

theorem row374 : RowHistogram (V2K14MovingAffine02.part14[6]) := by
  let r := V2K14MovingAffine02.part14[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R374.groups R374.strict
  · rw [show r.sourceIndex = 405 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R374.tape R374.word (explicit_masks _) R374.groups
      R374.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R374.weights by decide +kernel]
        exact R374.endpoints_ok) (sorted_of_strict _ R374.strict)

theorem row375 : RowHistogram (V2K14MovingAffine02.part14[7]) := by
  let r := V2K14MovingAffine02.part14[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R375.groups R375.strict
  · rw [show r.sourceIndex = 406 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R375.tape R375.word (explicit_masks _) R375.groups
      R375.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R375.weights by decide +kernel]
        exact R375.endpoints_ok) (sorted_of_strict _ R375.strict)

theorem V2K14GroupRows046_covered : ∀ r ∈ V2K14MovingAffine02.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row368
  · exact row369
  · exact row370
  · exact row371
  · exact row372
  · exact row373
  · exact row374
  · exact row375

end DistinctCycleLengths.V2K14Moving.GroupChecks
