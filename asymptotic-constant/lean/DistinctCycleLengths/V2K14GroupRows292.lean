module
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2336
public import DistinctCycleLengths.V2K14LargeTape292
public import DistinctCycleLengths.V2K14GroupEvidence2337
public import DistinctCycleLengths.V2K14MidShape128
public import DistinctCycleLengths.V2K14GroupEvidence2338
public import DistinctCycleLengths.V2K14LargeTape043
public import DistinctCycleLengths.V2K14GroupEvidence2339
public import DistinctCycleLengths.V2K14LargeTape290
public import DistinctCycleLengths.V2K14GroupEvidence2340
public import DistinctCycleLengths.V2K14MidShape059
public import DistinctCycleLengths.V2K14GroupEvidence2341
public import DistinctCycleLengths.V2K14LargeTape203
public import DistinctCycleLengths.V2K14GroupEvidence2342
public import DistinctCycleLengths.V2K14LargeTape010
public import DistinctCycleLengths.V2K14GroupEvidence2343
public import DistinctCycleLengths.V2K14LargeTape229

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2336 : RowHistogram (V2K14MovingAffine18.part4[0]) := by
  let r := V2K14MovingAffine18.part4[0]
  let s := (LargeSpectra.data292.complete LargeSpectra.valid292 LargeSpectra.unique292)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2336.groups R2336.strict
  · rw [show r.sourceIndex = 2380 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2336.tape R2336.word (canonical_masks LargeSpectra.data292 LargeSpectra.valid292 LargeSpectra.unique292 LargeSpectra.Tape292.bits LargeSpectra.Tape292.valid) R2336.groups
      R2336.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2336.weights by decide +kernel]
        exact R2336.endpoints_ok) (sorted_of_strict _ R2336.strict)

theorem row2337 : RowHistogram (V2K14MovingAffine18.part4[1]) := by
  let r := V2K14MovingAffine18.part4[1]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2337.groups R2337.strict
  · rw [show r.sourceIndex = 2381 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2337.tape R2337.word (explicit_masks _) R2337.groups
      R2337.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2337.weights by decide +kernel]
        exact R2337.endpoints_ok) (sorted_of_strict _ R2337.strict)

theorem row2338 : RowHistogram (V2K14MovingAffine18.part4[2]) := by
  let r := V2K14MovingAffine18.part4[2]
  let s := (LargeSpectra.data43.complete LargeSpectra.valid43 LargeSpectra.unique43)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2338.groups R2338.strict
  · rw [show r.sourceIndex = 2382 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2338.tape R2338.word (canonical_masks LargeSpectra.data43 LargeSpectra.valid43 LargeSpectra.unique43 LargeSpectra.Tape043.bits LargeSpectra.Tape043.valid) R2338.groups
      R2338.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2338.weights by decide +kernel]
        exact R2338.endpoints_ok) (sorted_of_strict _ R2338.strict)

theorem row2339 : RowHistogram (V2K14MovingAffine18.part4[3]) := by
  let r := V2K14MovingAffine18.part4[3]
  let s := (LargeSpectra.data290.complete LargeSpectra.valid290 LargeSpectra.unique290)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2339.groups R2339.strict
  · rw [show r.sourceIndex = 2383 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2339.tape R2339.word (canonical_masks LargeSpectra.data290 LargeSpectra.valid290 LargeSpectra.unique290 LargeSpectra.Tape290.bits LargeSpectra.Tape290.valid) R2339.groups
      R2339.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2339.weights by decide +kernel]
        exact R2339.endpoints_ok) (sorted_of_strict _ R2339.strict)

theorem row2340 : RowHistogram (V2K14MovingAffine18.part4[4]) := by
  let r := V2K14MovingAffine18.part4[4]
  let s := MidSpectra.shape59
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2340.groups R2340.strict
  · rw [show r.sourceIndex = 2384 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2340.tape R2340.word (explicit_masks _) R2340.groups
      R2340.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2340.weights by decide +kernel]
        exact R2340.endpoints_ok) (sorted_of_strict _ R2340.strict)

theorem row2341 : RowHistogram (V2K14MovingAffine18.part4[5]) := by
  let r := V2K14MovingAffine18.part4[5]
  let s := (LargeSpectra.data203.complete LargeSpectra.valid203 LargeSpectra.unique203)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2341.groups R2341.strict
  · rw [show r.sourceIndex = 2385 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2341.tape R2341.word (canonical_masks LargeSpectra.data203 LargeSpectra.valid203 LargeSpectra.unique203 LargeSpectra.Tape203.bits LargeSpectra.Tape203.valid) R2341.groups
      R2341.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2341.weights by decide +kernel]
        exact R2341.endpoints_ok) (sorted_of_strict _ R2341.strict)

theorem row2342 : RowHistogram (V2K14MovingAffine18.part4[6]) := by
  let r := V2K14MovingAffine18.part4[6]
  let s := (LargeSpectra.data10.complete LargeSpectra.valid10 LargeSpectra.unique10)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2342.groups R2342.strict
  · rw [show r.sourceIndex = 2386 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2342.tape R2342.word (canonical_masks LargeSpectra.data10 LargeSpectra.valid10 LargeSpectra.unique10 LargeSpectra.Tape010.bits LargeSpectra.Tape010.valid) R2342.groups
      R2342.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2342.weights by decide +kernel]
        exact R2342.endpoints_ok) (sorted_of_strict _ R2342.strict)

theorem row2343 : RowHistogram (V2K14MovingAffine18.part4[7]) := by
  let r := V2K14MovingAffine18.part4[7]
  let s := (LargeSpectra.data229.complete LargeSpectra.valid229 LargeSpectra.unique229)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2343.groups R2343.strict
  · rw [show r.sourceIndex = 2387 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2343.tape R2343.word (canonical_masks LargeSpectra.data229 LargeSpectra.valid229 LargeSpectra.unique229 LargeSpectra.Tape229.bits LargeSpectra.Tape229.valid) R2343.groups
      R2343.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2343.weights by decide +kernel]
        exact R2343.endpoints_ok) (sorted_of_strict _ R2343.strict)

theorem V2K14GroupRows292_covered : ∀ r ∈ V2K14MovingAffine18.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2336
  · exact row2337
  · exact row2338
  · exact row2339
  · exact row2340
  · exact row2341
  · exact row2342
  · exact row2343

end DistinctCycleLengths.V2K14Moving.GroupChecks
