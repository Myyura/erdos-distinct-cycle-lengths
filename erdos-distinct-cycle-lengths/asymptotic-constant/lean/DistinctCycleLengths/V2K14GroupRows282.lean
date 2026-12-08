module
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2256
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence2257
public import DistinctCycleLengths.V2K14MidShape010
public import DistinctCycleLengths.V2K14GroupEvidence2258
public import DistinctCycleLengths.V2K14MidShape000
public import DistinctCycleLengths.V2K14GroupEvidence2259
public import DistinctCycleLengths.V2K14GroupEvidence2260
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence2261
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14GroupEvidence2262
public import DistinctCycleLengths.V2K14MidShape024
public import DistinctCycleLengths.V2K14GroupEvidence2263

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2256 : RowHistogram (V2K14MovingAffine17.part10[0]) := by
  let r := V2K14MovingAffine17.part10[0]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2256.groups R2256.strict
  · rw [show r.sourceIndex = 2300 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2256.tape R2256.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2256.groups
      R2256.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2256.weights by decide +kernel]
        exact R2256.endpoints_ok) (sorted_of_strict _ R2256.strict)

theorem row2257 : RowHistogram (V2K14MovingAffine17.part10[1]) := by
  let r := V2K14MovingAffine17.part10[1]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2257.groups R2257.strict
  · rw [show r.sourceIndex = 2301 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2257.tape R2257.word (explicit_masks _) R2257.groups
      R2257.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2257.weights by decide +kernel]
        exact R2257.endpoints_ok) (sorted_of_strict _ R2257.strict)

theorem row2258 : RowHistogram (V2K14MovingAffine17.part10[2]) := by
  let r := V2K14MovingAffine17.part10[2]
  let s := MidSpectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2258.groups R2258.strict
  · rw [show r.sourceIndex = 2302 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2258.tape R2258.word (explicit_masks _) R2258.groups
      R2258.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2258.weights by decide +kernel]
        exact R2258.endpoints_ok) (sorted_of_strict _ R2258.strict)

theorem row2259 : RowHistogram (V2K14MovingAffine17.part10[3]) := by
  let r := V2K14MovingAffine17.part10[3]
  let s := MidSpectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2259.groups R2259.strict
  · rw [show r.sourceIndex = 2303 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2259.tape R2259.word (explicit_masks _) R2259.groups
      R2259.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2259.weights by decide +kernel]
        exact R2259.endpoints_ok) (sorted_of_strict _ R2259.strict)

theorem row2260 : RowHistogram (V2K14MovingAffine17.part10[4]) := by
  let r := V2K14MovingAffine17.part10[4]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2260.groups R2260.strict
  · rw [show r.sourceIndex = 2304 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2260.tape R2260.word (explicit_masks _) R2260.groups
      R2260.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2260.weights by decide +kernel]
        exact R2260.endpoints_ok) (sorted_of_strict _ R2260.strict)

theorem row2261 : RowHistogram (V2K14MovingAffine17.part10[5]) := by
  let r := V2K14MovingAffine17.part10[5]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2261.groups R2261.strict
  · rw [show r.sourceIndex = 2305 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R2261.tape R2261.word (explicit_masks _) R2261.groups
      R2261.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2261.weights by decide +kernel]
        exact R2261.endpoints_ok) (sorted_of_strict _ R2261.strict)

theorem row2262 : RowHistogram (V2K14MovingAffine17.part10[6]) := by
  let r := V2K14MovingAffine17.part10[6]
  let s := MidSpectra.shape24
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2262.groups R2262.strict
  · rw [show r.sourceIndex = 2306 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 95 R2262.tape R2262.word (explicit_masks _) R2262.groups
      R2262.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2262.weights by decide +kernel]
        exact R2262.endpoints_ok) (sorted_of_strict _ R2262.strict)

theorem row2263 : RowHistogram (V2K14MovingAffine17.part10[7]) := by
  let r := V2K14MovingAffine17.part10[7]
  let s := MidSpectra.shape24
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2263.groups R2263.strict
  · rw [show r.sourceIndex = 2307 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 95 R2263.tape R2263.word (explicit_masks _) R2263.groups
      R2263.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2263.weights by decide +kernel]
        exact R2263.endpoints_ok) (sorted_of_strict _ R2263.strict)

theorem V2K14GroupRows282_covered : ∀ r ∈ V2K14MovingAffine17.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2256
  · exact row2257
  · exact row2258
  · exact row2259
  · exact row2260
  · exact row2261
  · exact row2262
  · exact row2263

end DistinctCycleLengths.V2K14Moving.GroupChecks
