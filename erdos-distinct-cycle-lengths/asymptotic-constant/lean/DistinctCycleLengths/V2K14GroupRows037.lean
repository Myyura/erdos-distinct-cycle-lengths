module
public import DistinctCycleLengths.V2K14MovingAffine02
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0296
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0297
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0298
public import DistinctCycleLengths.V2K14GroupEvidence0299
public import DistinctCycleLengths.V2K14GroupEvidence0300
public import DistinctCycleLengths.V2K14GroupEvidence0301
public import DistinctCycleLengths.V2K14GroupEvidence0302
public import DistinctCycleLengths.V2K14GroupEvidence0303

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row296 : RowHistogram (V2K14MovingAffine02.part5[0]) := by
  let r := V2K14MovingAffine02.part5[0]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R296.groups R296.strict
  · rw [show r.sourceIndex = 327 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R296.tape R296.word (explicit_masks _) R296.groups
      R296.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R296.weights by decide +kernel]
        exact R296.endpoints_ok) (sorted_of_strict _ R296.strict)

theorem row297 : RowHistogram (V2K14MovingAffine02.part5[1]) := by
  let r := V2K14MovingAffine02.part5[1]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R297.groups R297.strict
  · rw [show r.sourceIndex = 328 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R297.tape R297.word (explicit_masks _) R297.groups
      R297.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R297.weights by decide +kernel]
        exact R297.endpoints_ok) (sorted_of_strict _ R297.strict)

theorem row298 : RowHistogram (V2K14MovingAffine02.part5[2]) := by
  let r := V2K14MovingAffine02.part5[2]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R298.groups R298.strict
  · rw [show r.sourceIndex = 329 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R298.tape R298.word (explicit_masks _) R298.groups
      R298.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R298.weights by decide +kernel]
        exact R298.endpoints_ok) (sorted_of_strict _ R298.strict)

theorem row299 : RowHistogram (V2K14MovingAffine02.part5[3]) := by
  let r := V2K14MovingAffine02.part5[3]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R299.groups R299.strict
  · rw [show r.sourceIndex = 330 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R299.tape R299.word (explicit_masks _) R299.groups
      R299.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R299.weights by decide +kernel]
        exact R299.endpoints_ok) (sorted_of_strict _ R299.strict)

theorem row300 : RowHistogram (V2K14MovingAffine02.part5[4]) := by
  let r := V2K14MovingAffine02.part5[4]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R300.groups R300.strict
  · rw [show r.sourceIndex = 331 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R300.tape R300.word (explicit_masks _) R300.groups
      R300.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R300.weights by decide +kernel]
        exact R300.endpoints_ok) (sorted_of_strict _ R300.strict)

theorem row301 : RowHistogram (V2K14MovingAffine02.part5[5]) := by
  let r := V2K14MovingAffine02.part5[5]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R301.groups R301.strict
  · rw [show r.sourceIndex = 332 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R301.tape R301.word (explicit_masks _) R301.groups
      R301.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R301.weights by decide +kernel]
        exact R301.endpoints_ok) (sorted_of_strict _ R301.strict)

theorem row302 : RowHistogram (V2K14MovingAffine02.part5[6]) := by
  let r := V2K14MovingAffine02.part5[6]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R302.groups R302.strict
  · rw [show r.sourceIndex = 333 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R302.tape R302.word (explicit_masks _) R302.groups
      R302.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R302.weights by decide +kernel]
        exact R302.endpoints_ok) (sorted_of_strict _ R302.strict)

theorem row303 : RowHistogram (V2K14MovingAffine02.part5[7]) := by
  let r := V2K14MovingAffine02.part5[7]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R303.groups R303.strict
  · rw [show r.sourceIndex = 334 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R303.tape R303.word (explicit_masks _) R303.groups
      R303.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R303.weights by decide +kernel]
        exact R303.endpoints_ok) (sorted_of_strict _ R303.strict)

theorem V2K14GroupRows037_covered : ∀ r ∈ V2K14MovingAffine02.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row296
  · exact row297
  · exact row298
  · exact row299
  · exact row300
  · exact row301
  · exact row302
  · exact row303

end DistinctCycleLengths.V2K14Moving.GroupChecks
