module
public import DistinctCycleLengths.V2K14MovingAffine02
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0312
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0313
public import DistinctCycleLengths.V2K14GroupEvidence0314
public import DistinctCycleLengths.V2K14GroupEvidence0315
public import DistinctCycleLengths.V2K14GroupEvidence0316
public import DistinctCycleLengths.V2K14GroupEvidence0317
public import DistinctCycleLengths.V2K14GroupEvidence0318
public import DistinctCycleLengths.V2K14GroupEvidence0319

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row312 : RowHistogram (V2K14MovingAffine02.part7[0]) := by
  let r := V2K14MovingAffine02.part7[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R312.groups R312.strict
  · rw [show r.sourceIndex = 343 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R312.tape R312.word (explicit_masks _) R312.groups
      R312.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R312.weights by decide +kernel]
        exact R312.endpoints_ok) (sorted_of_strict _ R312.strict)

theorem row313 : RowHistogram (V2K14MovingAffine02.part7[1]) := by
  let r := V2K14MovingAffine02.part7[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R313.groups R313.strict
  · rw [show r.sourceIndex = 344 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R313.tape R313.word (explicit_masks _) R313.groups
      R313.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R313.weights by decide +kernel]
        exact R313.endpoints_ok) (sorted_of_strict _ R313.strict)

theorem row314 : RowHistogram (V2K14MovingAffine02.part7[2]) := by
  let r := V2K14MovingAffine02.part7[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R314.groups R314.strict
  · rw [show r.sourceIndex = 345 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R314.tape R314.word (explicit_masks _) R314.groups
      R314.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R314.weights by decide +kernel]
        exact R314.endpoints_ok) (sorted_of_strict _ R314.strict)

theorem row315 : RowHistogram (V2K14MovingAffine02.part7[3]) := by
  let r := V2K14MovingAffine02.part7[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R315.groups R315.strict
  · rw [show r.sourceIndex = 346 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R315.tape R315.word (explicit_masks _) R315.groups
      R315.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R315.weights by decide +kernel]
        exact R315.endpoints_ok) (sorted_of_strict _ R315.strict)

theorem row316 : RowHistogram (V2K14MovingAffine02.part7[4]) := by
  let r := V2K14MovingAffine02.part7[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R316.groups R316.strict
  · rw [show r.sourceIndex = 347 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R316.tape R316.word (explicit_masks _) R316.groups
      R316.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R316.weights by decide +kernel]
        exact R316.endpoints_ok) (sorted_of_strict _ R316.strict)

theorem row317 : RowHistogram (V2K14MovingAffine02.part7[5]) := by
  let r := V2K14MovingAffine02.part7[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R317.groups R317.strict
  · rw [show r.sourceIndex = 348 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R317.tape R317.word (explicit_masks _) R317.groups
      R317.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R317.weights by decide +kernel]
        exact R317.endpoints_ok) (sorted_of_strict _ R317.strict)

theorem row318 : RowHistogram (V2K14MovingAffine02.part7[6]) := by
  let r := V2K14MovingAffine02.part7[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R318.groups R318.strict
  · rw [show r.sourceIndex = 349 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R318.tape R318.word (explicit_masks _) R318.groups
      R318.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R318.weights by decide +kernel]
        exact R318.endpoints_ok) (sorted_of_strict _ R318.strict)

theorem row319 : RowHistogram (V2K14MovingAffine02.part7[7]) := by
  let r := V2K14MovingAffine02.part7[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R319.groups R319.strict
  · rw [show r.sourceIndex = 350 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R319.tape R319.word (explicit_masks _) R319.groups
      R319.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R319.weights by decide +kernel]
        exact R319.endpoints_ok) (sorted_of_strict _ R319.strict)

theorem V2K14GroupRows039_covered : ∀ r ∈ V2K14MovingAffine02.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row312
  · exact row313
  · exact row314
  · exact row315
  · exact row316
  · exact row317
  · exact row318
  · exact row319

end DistinctCycleLengths.V2K14Moving.GroupChecks
