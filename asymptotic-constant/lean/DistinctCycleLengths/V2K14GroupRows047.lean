module
public import DistinctCycleLengths.V2K14MovingAffine02
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0376
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0377
public import DistinctCycleLengths.V2K14GroupEvidence0378
public import DistinctCycleLengths.V2K14GroupEvidence0379
public import DistinctCycleLengths.V2K14GroupEvidence0380
public import DistinctCycleLengths.V2K14GroupEvidence0381
public import DistinctCycleLengths.V2K14GroupEvidence0382
public import DistinctCycleLengths.V2K14Shape10
public import DistinctCycleLengths.V2K14GroupEvidence0383

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row376 : RowHistogram (V2K14MovingAffine02.part15[0]) := by
  let r := V2K14MovingAffine02.part15[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R376.groups R376.strict
  · rw [show r.sourceIndex = 407 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R376.tape R376.word (explicit_masks _) R376.groups
      R376.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R376.weights by decide +kernel]
        exact R376.endpoints_ok) (sorted_of_strict _ R376.strict)

theorem row377 : RowHistogram (V2K14MovingAffine02.part15[1]) := by
  let r := V2K14MovingAffine02.part15[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R377.groups R377.strict
  · rw [show r.sourceIndex = 408 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R377.tape R377.word (explicit_masks _) R377.groups
      R377.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R377.weights by decide +kernel]
        exact R377.endpoints_ok) (sorted_of_strict _ R377.strict)

theorem row378 : RowHistogram (V2K14MovingAffine02.part15[2]) := by
  let r := V2K14MovingAffine02.part15[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R378.groups R378.strict
  · rw [show r.sourceIndex = 409 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R378.tape R378.word (explicit_masks _) R378.groups
      R378.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R378.weights by decide +kernel]
        exact R378.endpoints_ok) (sorted_of_strict _ R378.strict)

theorem row379 : RowHistogram (V2K14MovingAffine02.part15[3]) := by
  let r := V2K14MovingAffine02.part15[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R379.groups R379.strict
  · rw [show r.sourceIndex = 410 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R379.tape R379.word (explicit_masks _) R379.groups
      R379.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R379.weights by decide +kernel]
        exact R379.endpoints_ok) (sorted_of_strict _ R379.strict)

theorem row380 : RowHistogram (V2K14MovingAffine02.part15[4]) := by
  let r := V2K14MovingAffine02.part15[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R380.groups R380.strict
  · rw [show r.sourceIndex = 411 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R380.tape R380.word (explicit_masks _) R380.groups
      R380.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R380.weights by decide +kernel]
        exact R380.endpoints_ok) (sorted_of_strict _ R380.strict)

theorem row381 : RowHistogram (V2K14MovingAffine02.part15[5]) := by
  let r := V2K14MovingAffine02.part15[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R381.groups R381.strict
  · rw [show r.sourceIndex = 412 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R381.tape R381.word (explicit_masks _) R381.groups
      R381.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R381.weights by decide +kernel]
        exact R381.endpoints_ok) (sorted_of_strict _ R381.strict)

theorem row382 : RowHistogram (V2K14MovingAffine02.part15[6]) := by
  let r := V2K14MovingAffine02.part15[6]
  let s := Spectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R382.groups R382.strict
  · rw [show r.sourceIndex = 413 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R382.tape R382.word (explicit_masks _) R382.groups
      R382.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R382.weights by decide +kernel]
        exact R382.endpoints_ok) (sorted_of_strict _ R382.strict)

theorem row383 : RowHistogram (V2K14MovingAffine02.part15[7]) := by
  let r := V2K14MovingAffine02.part15[7]
  let s := Spectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R383.groups R383.strict
  · rw [show r.sourceIndex = 414 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R383.tape R383.word (explicit_masks _) R383.groups
      R383.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R383.weights by decide +kernel]
        exact R383.endpoints_ok) (sorted_of_strict _ R383.strict)

theorem V2K14GroupRows047_covered : ∀ r ∈ V2K14MovingAffine02.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row376
  · exact row377
  · exact row378
  · exact row379
  · exact row380
  · exact row381
  · exact row382
  · exact row383

end DistinctCycleLengths.V2K14Moving.GroupChecks
