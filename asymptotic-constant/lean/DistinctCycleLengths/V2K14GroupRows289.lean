module
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2312
public import DistinctCycleLengths.V2K14LargeTape201
public import DistinctCycleLengths.V2K14GroupEvidence2313
public import DistinctCycleLengths.V2K14MidShape038
public import DistinctCycleLengths.V2K14GroupEvidence2314
public import DistinctCycleLengths.V2K14MidShape043
public import DistinctCycleLengths.V2K14GroupEvidence2315
public import DistinctCycleLengths.V2K14LargeTape321
public import DistinctCycleLengths.V2K14GroupEvidence2316
public import DistinctCycleLengths.V2K14MidShape065
public import DistinctCycleLengths.V2K14GroupEvidence2317
public import DistinctCycleLengths.V2K14LargeTape291
public import DistinctCycleLengths.V2K14GroupEvidence2318
public import DistinctCycleLengths.V2K14LargeTape125
public import DistinctCycleLengths.V2K14GroupEvidence2319
public import DistinctCycleLengths.V2K14LargeTape047

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2312 : RowHistogram (V2K14MovingAffine18.part1[0]) := by
  let r := V2K14MovingAffine18.part1[0]
  let s := (LargeSpectra.data201.complete LargeSpectra.valid201 LargeSpectra.unique201)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2312.groups R2312.strict
  · rw [show r.sourceIndex = 2356 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2312.tape R2312.word (canonical_masks LargeSpectra.data201 LargeSpectra.valid201 LargeSpectra.unique201 LargeSpectra.Tape201.bits LargeSpectra.Tape201.valid) R2312.groups
      R2312.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2312.weights by decide +kernel]
        exact R2312.endpoints_ok) (sorted_of_strict _ R2312.strict)

theorem row2313 : RowHistogram (V2K14MovingAffine18.part1[1]) := by
  let r := V2K14MovingAffine18.part1[1]
  let s := MidSpectra.shape38
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2313.groups R2313.strict
  · rw [show r.sourceIndex = 2357 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 209 R2313.tape R2313.word (explicit_masks _) R2313.groups
      R2313.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2313.weights by decide +kernel]
        exact R2313.endpoints_ok) (sorted_of_strict _ R2313.strict)

theorem row2314 : RowHistogram (V2K14MovingAffine18.part1[2]) := by
  let r := V2K14MovingAffine18.part1[2]
  let s := MidSpectra.shape43
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2314.groups R2314.strict
  · rw [show r.sourceIndex = 2358 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2314.tape R2314.word (explicit_masks _) R2314.groups
      R2314.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2314.weights by decide +kernel]
        exact R2314.endpoints_ok) (sorted_of_strict _ R2314.strict)

theorem row2315 : RowHistogram (V2K14MovingAffine18.part1[3]) := by
  let r := V2K14MovingAffine18.part1[3]
  let s := (LargeSpectra.data321.complete LargeSpectra.valid321 LargeSpectra.unique321)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2315.groups R2315.strict
  · rw [show r.sourceIndex = 2359 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2315.tape R2315.word (canonical_masks LargeSpectra.data321 LargeSpectra.valid321 LargeSpectra.unique321 LargeSpectra.Tape321.bits LargeSpectra.Tape321.valid) R2315.groups
      R2315.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2315.weights by decide +kernel]
        exact R2315.endpoints_ok) (sorted_of_strict _ R2315.strict)

theorem row2316 : RowHistogram (V2K14MovingAffine18.part1[4]) := by
  let r := V2K14MovingAffine18.part1[4]
  let s := MidSpectra.shape65
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2316.groups R2316.strict
  · rw [show r.sourceIndex = 2360 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2316.tape R2316.word (explicit_masks _) R2316.groups
      R2316.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2316.weights by decide +kernel]
        exact R2316.endpoints_ok) (sorted_of_strict _ R2316.strict)

theorem row2317 : RowHistogram (V2K14MovingAffine18.part1[5]) := by
  let r := V2K14MovingAffine18.part1[5]
  let s := (LargeSpectra.data291.complete LargeSpectra.valid291 LargeSpectra.unique291)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2317.groups R2317.strict
  · rw [show r.sourceIndex = 2361 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2317.tape R2317.word (canonical_masks LargeSpectra.data291 LargeSpectra.valid291 LargeSpectra.unique291 LargeSpectra.Tape291.bits LargeSpectra.Tape291.valid) R2317.groups
      R2317.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2317.weights by decide +kernel]
        exact R2317.endpoints_ok) (sorted_of_strict _ R2317.strict)

theorem row2318 : RowHistogram (V2K14MovingAffine18.part1[6]) := by
  let r := V2K14MovingAffine18.part1[6]
  let s := (LargeSpectra.data125.complete LargeSpectra.valid125 LargeSpectra.unique125)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2318.groups R2318.strict
  · rw [show r.sourceIndex = 2362 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2318.tape R2318.word (canonical_masks LargeSpectra.data125 LargeSpectra.valid125 LargeSpectra.unique125 LargeSpectra.Tape125.bits LargeSpectra.Tape125.valid) R2318.groups
      R2318.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2318.weights by decide +kernel]
        exact R2318.endpoints_ok) (sorted_of_strict _ R2318.strict)

theorem row2319 : RowHistogram (V2K14MovingAffine18.part1[7]) := by
  let r := V2K14MovingAffine18.part1[7]
  let s := (LargeSpectra.data47.complete LargeSpectra.valid47 LargeSpectra.unique47)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2319.groups R2319.strict
  · rw [show r.sourceIndex = 2363 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2319.tape R2319.word (canonical_masks LargeSpectra.data47 LargeSpectra.valid47 LargeSpectra.unique47 LargeSpectra.Tape047.bits LargeSpectra.Tape047.valid) R2319.groups
      R2319.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2319.weights by decide +kernel]
        exact R2319.endpoints_ok) (sorted_of_strict _ R2319.strict)

theorem V2K14GroupRows289_covered : ∀ r ∈ V2K14MovingAffine18.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2312
  · exact row2313
  · exact row2314
  · exact row2315
  · exact row2316
  · exact row2317
  · exact row2318
  · exact row2319

end DistinctCycleLengths.V2K14Moving.GroupChecks
