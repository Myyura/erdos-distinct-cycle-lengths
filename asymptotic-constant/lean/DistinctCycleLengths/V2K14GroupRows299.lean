module
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2392
public import DistinctCycleLengths.V2K14LargeTape302
public import DistinctCycleLengths.V2K14GroupEvidence2393
public import DistinctCycleLengths.V2K14LargeTape234
public import DistinctCycleLengths.V2K14GroupEvidence2394
public import DistinctCycleLengths.V2K14MidShape123
public import DistinctCycleLengths.V2K14GroupEvidence2395
public import DistinctCycleLengths.V2K14LargeTape266
public import DistinctCycleLengths.V2K14GroupEvidence2396
public import DistinctCycleLengths.V2K14LargeTape037
public import DistinctCycleLengths.V2K14GroupEvidence2397
public import DistinctCycleLengths.V2K14MidShape128
public import DistinctCycleLengths.V2K14GroupEvidence2398
public import DistinctCycleLengths.V2K14LargeTape225
public import DistinctCycleLengths.V2K14GroupEvidence2399

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2392 : RowHistogram (V2K14MovingAffine18.part11[0]) := by
  let r := V2K14MovingAffine18.part11[0]
  let s := (LargeSpectra.data302.complete LargeSpectra.valid302 LargeSpectra.unique302)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2392.groups R2392.strict
  · rw [show r.sourceIndex = 2436 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2392.tape R2392.word (canonical_masks LargeSpectra.data302 LargeSpectra.valid302 LargeSpectra.unique302 LargeSpectra.Tape302.bits LargeSpectra.Tape302.valid) R2392.groups
      R2392.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2392.weights by decide +kernel]
        exact R2392.endpoints_ok) (sorted_of_strict _ R2392.strict)

theorem row2393 : RowHistogram (V2K14MovingAffine18.part11[1]) := by
  let r := V2K14MovingAffine18.part11[1]
  let s := (LargeSpectra.data234.complete LargeSpectra.valid234 LargeSpectra.unique234)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2393.groups R2393.strict
  · rw [show r.sourceIndex = 2437 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2393.tape R2393.word (canonical_masks LargeSpectra.data234 LargeSpectra.valid234 LargeSpectra.unique234 LargeSpectra.Tape234.bits LargeSpectra.Tape234.valid) R2393.groups
      R2393.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2393.weights by decide +kernel]
        exact R2393.endpoints_ok) (sorted_of_strict _ R2393.strict)

theorem row2394 : RowHistogram (V2K14MovingAffine18.part11[2]) := by
  let r := V2K14MovingAffine18.part11[2]
  let s := MidSpectra.shape123
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2394.groups R2394.strict
  · rw [show r.sourceIndex = 2438 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 168 R2394.tape R2394.word (explicit_masks _) R2394.groups
      R2394.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2394.weights by decide +kernel]
        exact R2394.endpoints_ok) (sorted_of_strict _ R2394.strict)

theorem row2395 : RowHistogram (V2K14MovingAffine18.part11[3]) := by
  let r := V2K14MovingAffine18.part11[3]
  let s := (LargeSpectra.data266.complete LargeSpectra.valid266 LargeSpectra.unique266)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2395.groups R2395.strict
  · rw [show r.sourceIndex = 2439 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2395.tape R2395.word (canonical_masks LargeSpectra.data266 LargeSpectra.valid266 LargeSpectra.unique266 LargeSpectra.Tape266.bits LargeSpectra.Tape266.valid) R2395.groups
      R2395.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2395.weights by decide +kernel]
        exact R2395.endpoints_ok) (sorted_of_strict _ R2395.strict)

theorem row2396 : RowHistogram (V2K14MovingAffine18.part11[4]) := by
  let r := V2K14MovingAffine18.part11[4]
  let s := (LargeSpectra.data37.complete LargeSpectra.valid37 LargeSpectra.unique37)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2396.groups R2396.strict
  · rw [show r.sourceIndex = 2440 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2396.tape R2396.word (canonical_masks LargeSpectra.data37 LargeSpectra.valid37 LargeSpectra.unique37 LargeSpectra.Tape037.bits LargeSpectra.Tape037.valid) R2396.groups
      R2396.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2396.weights by decide +kernel]
        exact R2396.endpoints_ok) (sorted_of_strict _ R2396.strict)

theorem row2397 : RowHistogram (V2K14MovingAffine18.part11[5]) := by
  let r := V2K14MovingAffine18.part11[5]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2397.groups R2397.strict
  · rw [show r.sourceIndex = 2441 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2397.tape R2397.word (explicit_masks _) R2397.groups
      R2397.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2397.weights by decide +kernel]
        exact R2397.endpoints_ok) (sorted_of_strict _ R2397.strict)

theorem row2398 : RowHistogram (V2K14MovingAffine18.part11[6]) := by
  let r := V2K14MovingAffine18.part11[6]
  let s := (LargeSpectra.data225.complete LargeSpectra.valid225 LargeSpectra.unique225)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2398.groups R2398.strict
  · rw [show r.sourceIndex = 2442 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2398.tape R2398.word (canonical_masks LargeSpectra.data225 LargeSpectra.valid225 LargeSpectra.unique225 LargeSpectra.Tape225.bits LargeSpectra.Tape225.valid) R2398.groups
      R2398.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2398.weights by decide +kernel]
        exact R2398.endpoints_ok) (sorted_of_strict _ R2398.strict)

theorem row2399 : RowHistogram (V2K14MovingAffine18.part11[7]) := by
  let r := V2K14MovingAffine18.part11[7]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2399.groups R2399.strict
  · rw [show r.sourceIndex = 2443 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2399.tape R2399.word (explicit_masks _) R2399.groups
      R2399.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2399.weights by decide +kernel]
        exact R2399.endpoints_ok) (sorted_of_strict _ R2399.strict)

theorem V2K14GroupRows299_covered : ∀ r ∈ V2K14MovingAffine18.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2392
  · exact row2393
  · exact row2394
  · exact row2395
  · exact row2396
  · exact row2397
  · exact row2398
  · exact row2399

end DistinctCycleLengths.V2K14Moving.GroupChecks
