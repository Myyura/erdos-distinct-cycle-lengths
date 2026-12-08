module
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2304
public import DistinctCycleLengths.V2K14LargeTape258
public import DistinctCycleLengths.V2K14GroupEvidence2305
public import DistinctCycleLengths.V2K14LargeTape024
public import DistinctCycleLengths.V2K14GroupEvidence2306
public import DistinctCycleLengths.V2K14GroupEvidence2307
public import DistinctCycleLengths.V2K14LargeTape025
public import DistinctCycleLengths.V2K14GroupEvidence2308
public import DistinctCycleLengths.V2K14MidShape128
public import DistinctCycleLengths.V2K14GroupEvidence2309
public import DistinctCycleLengths.V2K14GroupEvidence2310
public import DistinctCycleLengths.V2K14LargeTape121
public import DistinctCycleLengths.V2K14GroupEvidence2311
public import DistinctCycleLengths.V2K14LargeTape144

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2304 : RowHistogram (V2K14MovingAffine18.part0[0]) := by
  let r := V2K14MovingAffine18.part0[0]
  let s := (LargeSpectra.data258.complete LargeSpectra.valid258 LargeSpectra.unique258)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2304.groups R2304.strict
  · rw [show r.sourceIndex = 2348 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2304.tape R2304.word (canonical_masks LargeSpectra.data258 LargeSpectra.valid258 LargeSpectra.unique258 LargeSpectra.Tape258.bits LargeSpectra.Tape258.valid) R2304.groups
      R2304.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R2304.weights by decide +kernel]
        exact R2304.endpoints_ok) (sorted_of_strict _ R2304.strict)

theorem row2305 : RowHistogram (V2K14MovingAffine18.part0[1]) := by
  let r := V2K14MovingAffine18.part0[1]
  let s := (LargeSpectra.data24.complete LargeSpectra.valid24 LargeSpectra.unique24)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2305.groups R2305.strict
  · rw [show r.sourceIndex = 2349 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2305.tape R2305.word (canonical_masks LargeSpectra.data24 LargeSpectra.valid24 LargeSpectra.unique24 LargeSpectra.Tape024.bits LargeSpectra.Tape024.valid) R2305.groups
      R2305.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2305.weights by decide +kernel]
        exact R2305.endpoints_ok) (sorted_of_strict _ R2305.strict)

theorem row2306 : RowHistogram (V2K14MovingAffine18.part0[2]) := by
  let r := V2K14MovingAffine18.part0[2]
  let s := (LargeSpectra.data24.complete LargeSpectra.valid24 LargeSpectra.unique24)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2306.groups R2306.strict
  · rw [show r.sourceIndex = 2350 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2306.tape R2306.word (canonical_masks LargeSpectra.data24 LargeSpectra.valid24 LargeSpectra.unique24 LargeSpectra.Tape024.bits LargeSpectra.Tape024.valid) R2306.groups
      R2306.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2306.weights by decide +kernel]
        exact R2306.endpoints_ok) (sorted_of_strict _ R2306.strict)

theorem row2307 : RowHistogram (V2K14MovingAffine18.part0[3]) := by
  let r := V2K14MovingAffine18.part0[3]
  let s := (LargeSpectra.data25.complete LargeSpectra.valid25 LargeSpectra.unique25)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2307.groups R2307.strict
  · rw [show r.sourceIndex = 2351 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2307.tape R2307.word (canonical_masks LargeSpectra.data25 LargeSpectra.valid25 LargeSpectra.unique25 LargeSpectra.Tape025.bits LargeSpectra.Tape025.valid) R2307.groups
      R2307.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2307.weights by decide +kernel]
        exact R2307.endpoints_ok) (sorted_of_strict _ R2307.strict)

theorem row2308 : RowHistogram (V2K14MovingAffine18.part0[4]) := by
  let r := V2K14MovingAffine18.part0[4]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2308.groups R2308.strict
  · rw [show r.sourceIndex = 2352 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2308.tape R2308.word (explicit_masks _) R2308.groups
      R2308.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2308.weights by decide +kernel]
        exact R2308.endpoints_ok) (sorted_of_strict _ R2308.strict)

theorem row2309 : RowHistogram (V2K14MovingAffine18.part0[5]) := by
  let r := V2K14MovingAffine18.part0[5]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2309.groups R2309.strict
  · rw [show r.sourceIndex = 2353 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2309.tape R2309.word (explicit_masks _) R2309.groups
      R2309.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2309.weights by decide +kernel]
        exact R2309.endpoints_ok) (sorted_of_strict _ R2309.strict)

theorem row2310 : RowHistogram (V2K14MovingAffine18.part0[6]) := by
  let r := V2K14MovingAffine18.part0[6]
  let s := (LargeSpectra.data121.complete LargeSpectra.valid121 LargeSpectra.unique121)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2310.groups R2310.strict
  · rw [show r.sourceIndex = 2354 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2310.tape R2310.word (canonical_masks LargeSpectra.data121 LargeSpectra.valid121 LargeSpectra.unique121 LargeSpectra.Tape121.bits LargeSpectra.Tape121.valid) R2310.groups
      R2310.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2310.weights by decide +kernel]
        exact R2310.endpoints_ok) (sorted_of_strict _ R2310.strict)

theorem row2311 : RowHistogram (V2K14MovingAffine18.part0[7]) := by
  let r := V2K14MovingAffine18.part0[7]
  let s := (LargeSpectra.data144.complete LargeSpectra.valid144 LargeSpectra.unique144)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2311.groups R2311.strict
  · rw [show r.sourceIndex = 2355 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2311.tape R2311.word (canonical_masks LargeSpectra.data144 LargeSpectra.valid144 LargeSpectra.unique144 LargeSpectra.Tape144.bits LargeSpectra.Tape144.valid) R2311.groups
      R2311.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2311.weights by decide +kernel]
        exact R2311.endpoints_ok) (sorted_of_strict _ R2311.strict)

theorem V2K14GroupRows288_covered : ∀ r ∈ V2K14MovingAffine18.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2304
  · exact row2305
  · exact row2306
  · exact row2307
  · exact row2308
  · exact row2309
  · exact row2310
  · exact row2311

end DistinctCycleLengths.V2K14Moving.GroupChecks
