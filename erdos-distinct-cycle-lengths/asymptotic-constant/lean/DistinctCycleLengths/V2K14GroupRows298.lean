module
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2384
public import DistinctCycleLengths.V2K14LargeTape340
public import DistinctCycleLengths.V2K14GroupEvidence2385
public import DistinctCycleLengths.V2K14MidShape035
public import DistinctCycleLengths.V2K14GroupEvidence2386
public import DistinctCycleLengths.V2K14LargeTape330
public import DistinctCycleLengths.V2K14GroupEvidence2387
public import DistinctCycleLengths.V2K14MidShape128
public import DistinctCycleLengths.V2K14GroupEvidence2388
public import DistinctCycleLengths.V2K14LargeTape261
public import DistinctCycleLengths.V2K14GroupEvidence2389
public import DistinctCycleLengths.V2K14LargeTape088
public import DistinctCycleLengths.V2K14GroupEvidence2390
public import DistinctCycleLengths.V2K14GroupEvidence2391
public import DistinctCycleLengths.V2K14LargeTape166

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2384 : RowHistogram (V2K14MovingAffine18.part10[0]) := by
  let r := V2K14MovingAffine18.part10[0]
  let s := (LargeSpectra.data340.complete LargeSpectra.valid340 LargeSpectra.unique340)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2384.groups R2384.strict
  · rw [show r.sourceIndex = 2428 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2384.tape R2384.word (canonical_masks LargeSpectra.data340 LargeSpectra.valid340 LargeSpectra.unique340 LargeSpectra.Tape340.bits LargeSpectra.Tape340.valid) R2384.groups
      R2384.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2384.weights by decide +kernel]
        exact R2384.endpoints_ok) (sorted_of_strict _ R2384.strict)

theorem row2385 : RowHistogram (V2K14MovingAffine18.part10[1]) := by
  let r := V2K14MovingAffine18.part10[1]
  let s := MidSpectra.shape35
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2385.groups R2385.strict
  · rw [show r.sourceIndex = 2429 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 197 R2385.tape R2385.word (explicit_masks _) R2385.groups
      R2385.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2385.weights by decide +kernel]
        exact R2385.endpoints_ok) (sorted_of_strict _ R2385.strict)

theorem row2386 : RowHistogram (V2K14MovingAffine18.part10[2]) := by
  let r := V2K14MovingAffine18.part10[2]
  let s := (LargeSpectra.data330.complete LargeSpectra.valid330 LargeSpectra.unique330)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2386.groups R2386.strict
  · rw [show r.sourceIndex = 2430 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2386.tape R2386.word (canonical_masks LargeSpectra.data330 LargeSpectra.valid330 LargeSpectra.unique330 LargeSpectra.Tape330.bits LargeSpectra.Tape330.valid) R2386.groups
      R2386.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2386.weights by decide +kernel]
        exact R2386.endpoints_ok) (sorted_of_strict _ R2386.strict)

theorem row2387 : RowHistogram (V2K14MovingAffine18.part10[3]) := by
  let r := V2K14MovingAffine18.part10[3]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2387.groups R2387.strict
  · rw [show r.sourceIndex = 2431 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2387.tape R2387.word (explicit_masks _) R2387.groups
      R2387.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2387.weights by decide +kernel]
        exact R2387.endpoints_ok) (sorted_of_strict _ R2387.strict)

theorem row2388 : RowHistogram (V2K14MovingAffine18.part10[4]) := by
  let r := V2K14MovingAffine18.part10[4]
  let s := (LargeSpectra.data261.complete LargeSpectra.valid261 LargeSpectra.unique261)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2388.groups R2388.strict
  · rw [show r.sourceIndex = 2432 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2388.tape R2388.word (canonical_masks LargeSpectra.data261 LargeSpectra.valid261 LargeSpectra.unique261 LargeSpectra.Tape261.bits LargeSpectra.Tape261.valid) R2388.groups
      R2388.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2388.weights by decide +kernel]
        exact R2388.endpoints_ok) (sorted_of_strict _ R2388.strict)

theorem row2389 : RowHistogram (V2K14MovingAffine18.part10[5]) := by
  let r := V2K14MovingAffine18.part10[5]
  let s := (LargeSpectra.data88.complete LargeSpectra.valid88 LargeSpectra.unique88)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2389.groups R2389.strict
  · rw [show r.sourceIndex = 2433 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2389.tape R2389.word (canonical_masks LargeSpectra.data88 LargeSpectra.valid88 LargeSpectra.unique88 LargeSpectra.Tape088.bits LargeSpectra.Tape088.valid) R2389.groups
      R2389.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2389.weights by decide +kernel]
        exact R2389.endpoints_ok) (sorted_of_strict _ R2389.strict)

theorem row2390 : RowHistogram (V2K14MovingAffine18.part10[6]) := by
  let r := V2K14MovingAffine18.part10[6]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2390.groups R2390.strict
  · rw [show r.sourceIndex = 2434 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2390.tape R2390.word (explicit_masks _) R2390.groups
      R2390.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2390.weights by decide +kernel]
        exact R2390.endpoints_ok) (sorted_of_strict _ R2390.strict)

theorem row2391 : RowHistogram (V2K14MovingAffine18.part10[7]) := by
  let r := V2K14MovingAffine18.part10[7]
  let s := (LargeSpectra.data166.complete LargeSpectra.valid166 LargeSpectra.unique166)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2391.groups R2391.strict
  · rw [show r.sourceIndex = 2435 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2391.tape R2391.word (canonical_masks LargeSpectra.data166 LargeSpectra.valid166 LargeSpectra.unique166 LargeSpectra.Tape166.bits LargeSpectra.Tape166.valid) R2391.groups
      R2391.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2391.weights by decide +kernel]
        exact R2391.endpoints_ok) (sorted_of_strict _ R2391.strict)

theorem V2K14GroupRows298_covered : ∀ r ∈ V2K14MovingAffine18.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2384
  · exact row2385
  · exact row2386
  · exact row2387
  · exact row2388
  · exact row2389
  · exact row2390
  · exact row2391

end DistinctCycleLengths.V2K14Moving.GroupChecks
