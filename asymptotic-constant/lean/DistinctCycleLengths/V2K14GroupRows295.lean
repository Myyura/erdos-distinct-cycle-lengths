module
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2360
public import DistinctCycleLengths.V2K14LargeTape148
public import DistinctCycleLengths.V2K14GroupEvidence2361
public import DistinctCycleLengths.V2K14MidShape123
public import DistinctCycleLengths.V2K14GroupEvidence2362
public import DistinctCycleLengths.V2K14MidShape073
public import DistinctCycleLengths.V2K14GroupEvidence2363
public import DistinctCycleLengths.V2K14MidShape042
public import DistinctCycleLengths.V2K14GroupEvidence2364
public import DistinctCycleLengths.V2K14LargeTape033
public import DistinctCycleLengths.V2K14GroupEvidence2365
public import DistinctCycleLengths.V2K14LargeTape205
public import DistinctCycleLengths.V2K14GroupEvidence2366
public import DistinctCycleLengths.V2K14LargeTape077
public import DistinctCycleLengths.V2K14GroupEvidence2367
public import DistinctCycleLengths.V2K14MidShape019

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2360 : RowHistogram (V2K14MovingAffine18.part7[0]) := by
  let r := V2K14MovingAffine18.part7[0]
  let s := (LargeSpectra.data148.complete LargeSpectra.valid148 LargeSpectra.unique148)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2360.groups R2360.strict
  · rw [show r.sourceIndex = 2404 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2360.tape R2360.word (canonical_masks LargeSpectra.data148 LargeSpectra.valid148 LargeSpectra.unique148 LargeSpectra.Tape148.bits LargeSpectra.Tape148.valid) R2360.groups
      R2360.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2360.weights by decide +kernel]
        exact R2360.endpoints_ok) (sorted_of_strict _ R2360.strict)

theorem row2361 : RowHistogram (V2K14MovingAffine18.part7[1]) := by
  let r := V2K14MovingAffine18.part7[1]
  let s := MidSpectra.shape123
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2361.groups R2361.strict
  · rw [show r.sourceIndex = 2405 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 168 R2361.tape R2361.word (explicit_masks _) R2361.groups
      R2361.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2361.weights by decide +kernel]
        exact R2361.endpoints_ok) (sorted_of_strict _ R2361.strict)

theorem row2362 : RowHistogram (V2K14MovingAffine18.part7[2]) := by
  let r := V2K14MovingAffine18.part7[2]
  let s := MidSpectra.shape73
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2362.groups R2362.strict
  · rw [show r.sourceIndex = 2406 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2362.tape R2362.word (explicit_masks _) R2362.groups
      R2362.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2362.weights by decide +kernel]
        exact R2362.endpoints_ok) (sorted_of_strict _ R2362.strict)

theorem row2363 : RowHistogram (V2K14MovingAffine18.part7[3]) := by
  let r := V2K14MovingAffine18.part7[3]
  let s := MidSpectra.shape42
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2363.groups R2363.strict
  · rw [show r.sourceIndex = 2407 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2363.tape R2363.word (explicit_masks _) R2363.groups
      R2363.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2363.weights by decide +kernel]
        exact R2363.endpoints_ok) (sorted_of_strict _ R2363.strict)

theorem row2364 : RowHistogram (V2K14MovingAffine18.part7[4]) := by
  let r := V2K14MovingAffine18.part7[4]
  let s := (LargeSpectra.data33.complete LargeSpectra.valid33 LargeSpectra.unique33)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2364.groups R2364.strict
  · rw [show r.sourceIndex = 2408 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2364.tape R2364.word (canonical_masks LargeSpectra.data33 LargeSpectra.valid33 LargeSpectra.unique33 LargeSpectra.Tape033.bits LargeSpectra.Tape033.valid) R2364.groups
      R2364.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2364.weights by decide +kernel]
        exact R2364.endpoints_ok) (sorted_of_strict _ R2364.strict)

theorem row2365 : RowHistogram (V2K14MovingAffine18.part7[5]) := by
  let r := V2K14MovingAffine18.part7[5]
  let s := (LargeSpectra.data205.complete LargeSpectra.valid205 LargeSpectra.unique205)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2365.groups R2365.strict
  · rw [show r.sourceIndex = 2409 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2365.tape R2365.word (canonical_masks LargeSpectra.data205 LargeSpectra.valid205 LargeSpectra.unique205 LargeSpectra.Tape205.bits LargeSpectra.Tape205.valid) R2365.groups
      R2365.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2365.weights by decide +kernel]
        exact R2365.endpoints_ok) (sorted_of_strict _ R2365.strict)

theorem row2366 : RowHistogram (V2K14MovingAffine18.part7[6]) := by
  let r := V2K14MovingAffine18.part7[6]
  let s := (LargeSpectra.data77.complete LargeSpectra.valid77 LargeSpectra.unique77)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2366.groups R2366.strict
  · rw [show r.sourceIndex = 2410 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2366.tape R2366.word (canonical_masks LargeSpectra.data77 LargeSpectra.valid77 LargeSpectra.unique77 LargeSpectra.Tape077.bits LargeSpectra.Tape077.valid) R2366.groups
      R2366.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2366.weights by decide +kernel]
        exact R2366.endpoints_ok) (sorted_of_strict _ R2366.strict)

theorem row2367 : RowHistogram (V2K14MovingAffine18.part7[7]) := by
  let r := V2K14MovingAffine18.part7[7]
  let s := MidSpectra.shape19
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2367.groups R2367.strict
  · rw [show r.sourceIndex = 2411 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2367.tape R2367.word (explicit_masks _) R2367.groups
      R2367.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2367.weights by decide +kernel]
        exact R2367.endpoints_ok) (sorted_of_strict _ R2367.strict)

theorem V2K14GroupRows295_covered : ∀ r ∈ V2K14MovingAffine18.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2360
  · exact row2361
  · exact row2362
  · exact row2363
  · exact row2364
  · exact row2365
  · exact row2366
  · exact row2367

end DistinctCycleLengths.V2K14Moving.GroupChecks
