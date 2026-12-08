module
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2352
public import DistinctCycleLengths.V2K14MidShape053
public import DistinctCycleLengths.V2K14GroupEvidence2353
public import DistinctCycleLengths.V2K14LargeTape006
public import DistinctCycleLengths.V2K14GroupEvidence2354
public import DistinctCycleLengths.V2K14LargeTape026
public import DistinctCycleLengths.V2K14GroupEvidence2355
public import DistinctCycleLengths.V2K14MidShape128
public import DistinctCycleLengths.V2K14GroupEvidence2356
public import DistinctCycleLengths.V2K14MidShape040
public import DistinctCycleLengths.V2K14GroupEvidence2357
public import DistinctCycleLengths.V2K14MidShape011
public import DistinctCycleLengths.V2K14GroupEvidence2358
public import DistinctCycleLengths.V2K14LargeTape090
public import DistinctCycleLengths.V2K14GroupEvidence2359
public import DistinctCycleLengths.V2K14MidShape125

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2352 : RowHistogram (V2K14MovingAffine18.part6[0]) := by
  let r := V2K14MovingAffine18.part6[0]
  let s := MidSpectra.shape53
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2352.groups R2352.strict
  · rw [show r.sourceIndex = 2396 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2352.tape R2352.word (explicit_masks _) R2352.groups
      R2352.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2352.weights by decide +kernel]
        exact R2352.endpoints_ok) (sorted_of_strict _ R2352.strict)

theorem row2353 : RowHistogram (V2K14MovingAffine18.part6[1]) := by
  let r := V2K14MovingAffine18.part6[1]
  let s := (LargeSpectra.data6.complete LargeSpectra.valid6 LargeSpectra.unique6)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2353.groups R2353.strict
  · rw [show r.sourceIndex = 2397 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2353.tape R2353.word (canonical_masks LargeSpectra.data6 LargeSpectra.valid6 LargeSpectra.unique6 LargeSpectra.Tape006.bits LargeSpectra.Tape006.valid) R2353.groups
      R2353.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2353.weights by decide +kernel]
        exact R2353.endpoints_ok) (sorted_of_strict _ R2353.strict)

theorem row2354 : RowHistogram (V2K14MovingAffine18.part6[2]) := by
  let r := V2K14MovingAffine18.part6[2]
  let s := (LargeSpectra.data26.complete LargeSpectra.valid26 LargeSpectra.unique26)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2354.groups R2354.strict
  · rw [show r.sourceIndex = 2398 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2354.tape R2354.word (canonical_masks LargeSpectra.data26 LargeSpectra.valid26 LargeSpectra.unique26 LargeSpectra.Tape026.bits LargeSpectra.Tape026.valid) R2354.groups
      R2354.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2354.weights by decide +kernel]
        exact R2354.endpoints_ok) (sorted_of_strict _ R2354.strict)

theorem row2355 : RowHistogram (V2K14MovingAffine18.part6[3]) := by
  let r := V2K14MovingAffine18.part6[3]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2355.groups R2355.strict
  · rw [show r.sourceIndex = 2399 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2355.tape R2355.word (explicit_masks _) R2355.groups
      R2355.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2355.weights by decide +kernel]
        exact R2355.endpoints_ok) (sorted_of_strict _ R2355.strict)

theorem row2356 : RowHistogram (V2K14MovingAffine18.part6[4]) := by
  let r := V2K14MovingAffine18.part6[4]
  let s := MidSpectra.shape40
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2356.groups R2356.strict
  · rw [show r.sourceIndex = 2400 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2356.tape R2356.word (explicit_masks _) R2356.groups
      R2356.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2356.weights by decide +kernel]
        exact R2356.endpoints_ok) (sorted_of_strict _ R2356.strict)

theorem row2357 : RowHistogram (V2K14MovingAffine18.part6[5]) := by
  let r := V2K14MovingAffine18.part6[5]
  let s := MidSpectra.shape11
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2357.groups R2357.strict
  · rw [show r.sourceIndex = 2401 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2357.tape R2357.word (explicit_masks _) R2357.groups
      R2357.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2357.weights by decide +kernel]
        exact R2357.endpoints_ok) (sorted_of_strict _ R2357.strict)

theorem row2358 : RowHistogram (V2K14MovingAffine18.part6[6]) := by
  let r := V2K14MovingAffine18.part6[6]
  let s := (LargeSpectra.data90.complete LargeSpectra.valid90 LargeSpectra.unique90)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2358.groups R2358.strict
  · rw [show r.sourceIndex = 2402 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2358.tape R2358.word (canonical_masks LargeSpectra.data90 LargeSpectra.valid90 LargeSpectra.unique90 LargeSpectra.Tape090.bits LargeSpectra.Tape090.valid) R2358.groups
      R2358.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2358.weights by decide +kernel]
        exact R2358.endpoints_ok) (sorted_of_strict _ R2358.strict)

theorem row2359 : RowHistogram (V2K14MovingAffine18.part6[7]) := by
  let r := V2K14MovingAffine18.part6[7]
  let s := MidSpectra.shape125
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2359.groups R2359.strict
  · rw [show r.sourceIndex = 2403 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 180 R2359.tape R2359.word (explicit_masks _) R2359.groups
      R2359.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2359.weights by decide +kernel]
        exact R2359.endpoints_ok) (sorted_of_strict _ R2359.strict)

theorem V2K14GroupRows294_covered : ∀ r ∈ V2K14MovingAffine18.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2352
  · exact row2353
  · exact row2354
  · exact row2355
  · exact row2356
  · exact row2357
  · exact row2358
  · exact row2359

end DistinctCycleLengths.V2K14Moving.GroupChecks
