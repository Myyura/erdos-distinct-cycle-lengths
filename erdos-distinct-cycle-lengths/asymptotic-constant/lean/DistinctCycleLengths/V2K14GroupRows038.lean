module
public import DistinctCycleLengths.V2K14MovingAffine02
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0304
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0305
public import DistinctCycleLengths.V2K14GroupEvidence0306
public import DistinctCycleLengths.V2K14GroupEvidence0307
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0308
public import DistinctCycleLengths.V2K14GroupEvidence0309
public import DistinctCycleLengths.V2K14GroupEvidence0310
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0311

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row304 : RowHistogram (V2K14MovingAffine02.part6[0]) := by
  let r := V2K14MovingAffine02.part6[0]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R304.groups R304.strict
  · rw [show r.sourceIndex = 335 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R304.tape R304.word (explicit_masks _) R304.groups
      R304.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R304.weights by decide +kernel]
        exact R304.endpoints_ok) (sorted_of_strict _ R304.strict)

theorem row305 : RowHistogram (V2K14MovingAffine02.part6[1]) := by
  let r := V2K14MovingAffine02.part6[1]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R305.groups R305.strict
  · rw [show r.sourceIndex = 336 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R305.tape R305.word (explicit_masks _) R305.groups
      R305.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R305.weights by decide +kernel]
        exact R305.endpoints_ok) (sorted_of_strict _ R305.strict)

theorem row306 : RowHistogram (V2K14MovingAffine02.part6[2]) := by
  let r := V2K14MovingAffine02.part6[2]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R306.groups R306.strict
  · rw [show r.sourceIndex = 337 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R306.tape R306.word (explicit_masks _) R306.groups
      R306.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R306.weights by decide +kernel]
        exact R306.endpoints_ok) (sorted_of_strict _ R306.strict)

theorem row307 : RowHistogram (V2K14MovingAffine02.part6[3]) := by
  let r := V2K14MovingAffine02.part6[3]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R307.groups R307.strict
  · rw [show r.sourceIndex = 338 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R307.tape R307.word (explicit_masks _) R307.groups
      R307.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R307.weights by decide +kernel]
        exact R307.endpoints_ok) (sorted_of_strict _ R307.strict)

theorem row308 : RowHistogram (V2K14MovingAffine02.part6[4]) := by
  let r := V2K14MovingAffine02.part6[4]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R308.groups R308.strict
  · rw [show r.sourceIndex = 339 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R308.tape R308.word (explicit_masks _) R308.groups
      R308.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R308.weights by decide +kernel]
        exact R308.endpoints_ok) (sorted_of_strict _ R308.strict)

theorem row309 : RowHistogram (V2K14MovingAffine02.part6[5]) := by
  let r := V2K14MovingAffine02.part6[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R309.groups R309.strict
  · rw [show r.sourceIndex = 340 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R309.tape R309.word (explicit_masks _) R309.groups
      R309.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R309.weights by decide +kernel]
        exact R309.endpoints_ok) (sorted_of_strict _ R309.strict)

theorem row310 : RowHistogram (V2K14MovingAffine02.part6[6]) := by
  let r := V2K14MovingAffine02.part6[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R310.groups R310.strict
  · rw [show r.sourceIndex = 341 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R310.tape R310.word (explicit_masks _) R310.groups
      R310.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R310.weights by decide +kernel]
        exact R310.endpoints_ok) (sorted_of_strict _ R310.strict)

theorem row311 : RowHistogram (V2K14MovingAffine02.part6[7]) := by
  let r := V2K14MovingAffine02.part6[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R311.groups R311.strict
  · rw [show r.sourceIndex = 342 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R311.tape R311.word (explicit_masks _) R311.groups
      R311.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R311.weights by decide +kernel]
        exact R311.endpoints_ok) (sorted_of_strict _ R311.strict)

theorem V2K14GroupRows038_covered : ∀ r ∈ V2K14MovingAffine02.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row304
  · exact row305
  · exact row306
  · exact row307
  · exact row308
  · exact row309
  · exact row310
  · exact row311

end DistinctCycleLengths.V2K14Moving.GroupChecks
