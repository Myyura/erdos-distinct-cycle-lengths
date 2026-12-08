module
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2520
public import DistinctCycleLengths.V2K14LargeTape277
public import DistinctCycleLengths.V2K14GroupEvidence2521
public import DistinctCycleLengths.V2K14GroupEvidence2522
public import DistinctCycleLengths.V2K14LargeTape299
public import DistinctCycleLengths.V2K14GroupEvidence2523
public import DistinctCycleLengths.V2K14LargeTape156
public import DistinctCycleLengths.V2K14GroupEvidence2524
public import DistinctCycleLengths.V2K14GroupEvidence2525
public import DistinctCycleLengths.V2K14GroupEvidence2526
public import DistinctCycleLengths.V2K14LargeTape236
public import DistinctCycleLengths.V2K14GroupEvidence2527
public import DistinctCycleLengths.V2K14LargeTape288

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2520 : RowHistogram (V2K14MovingAffine19.part11[0]) := by
  let r := V2K14MovingAffine19.part11[0]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2520.groups R2520.strict
  · rw [show r.sourceIndex = 2564 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2520.tape R2520.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R2520.groups
      R2520.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2520.weights by decide +kernel]
        exact R2520.endpoints_ok) (sorted_of_strict _ R2520.strict)

theorem row2521 : RowHistogram (V2K14MovingAffine19.part11[1]) := by
  let r := V2K14MovingAffine19.part11[1]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2521.groups R2521.strict
  · rw [show r.sourceIndex = 2565 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2521.tape R2521.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R2521.groups
      R2521.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2521.weights by decide +kernel]
        exact R2521.endpoints_ok) (sorted_of_strict _ R2521.strict)

theorem row2522 : RowHistogram (V2K14MovingAffine19.part11[2]) := by
  let r := V2K14MovingAffine19.part11[2]
  let s := (LargeSpectra.data299.complete LargeSpectra.valid299 LargeSpectra.unique299)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2522.groups R2522.strict
  · rw [show r.sourceIndex = 2566 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2522.tape R2522.word (canonical_masks LargeSpectra.data299 LargeSpectra.valid299 LargeSpectra.unique299 LargeSpectra.Tape299.bits LargeSpectra.Tape299.valid) R2522.groups
      R2522.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2522.weights by decide +kernel]
        exact R2522.endpoints_ok) (sorted_of_strict _ R2522.strict)

theorem row2523 : RowHistogram (V2K14MovingAffine19.part11[3]) := by
  let r := V2K14MovingAffine19.part11[3]
  let s := (LargeSpectra.data156.complete LargeSpectra.valid156 LargeSpectra.unique156)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2523.groups R2523.strict
  · rw [show r.sourceIndex = 2567 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2523.tape R2523.word (canonical_masks LargeSpectra.data156 LargeSpectra.valid156 LargeSpectra.unique156 LargeSpectra.Tape156.bits LargeSpectra.Tape156.valid) R2523.groups
      R2523.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2523.weights by decide +kernel]
        exact R2523.endpoints_ok) (sorted_of_strict _ R2523.strict)

theorem row2524 : RowHistogram (V2K14MovingAffine19.part11[4]) := by
  let r := V2K14MovingAffine19.part11[4]
  let s := (LargeSpectra.data156.complete LargeSpectra.valid156 LargeSpectra.unique156)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2524.groups R2524.strict
  · rw [show r.sourceIndex = 2568 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2524.tape R2524.word (canonical_masks LargeSpectra.data156 LargeSpectra.valid156 LargeSpectra.unique156 LargeSpectra.Tape156.bits LargeSpectra.Tape156.valid) R2524.groups
      R2524.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2524.weights by decide +kernel]
        exact R2524.endpoints_ok) (sorted_of_strict _ R2524.strict)

theorem row2525 : RowHistogram (V2K14MovingAffine19.part11[5]) := by
  let r := V2K14MovingAffine19.part11[5]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2525.groups R2525.strict
  · rw [show r.sourceIndex = 2569 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2525.tape R2525.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R2525.groups
      R2525.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2525.weights by decide +kernel]
        exact R2525.endpoints_ok) (sorted_of_strict _ R2525.strict)

theorem row2526 : RowHistogram (V2K14MovingAffine19.part11[6]) := by
  let r := V2K14MovingAffine19.part11[6]
  let s := (LargeSpectra.data236.complete LargeSpectra.valid236 LargeSpectra.unique236)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2526.groups R2526.strict
  · rw [show r.sourceIndex = 2570 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2526.tape R2526.word (canonical_masks LargeSpectra.data236 LargeSpectra.valid236 LargeSpectra.unique236 LargeSpectra.Tape236.bits LargeSpectra.Tape236.valid) R2526.groups
      R2526.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2526.weights by decide +kernel]
        exact R2526.endpoints_ok) (sorted_of_strict _ R2526.strict)

theorem row2527 : RowHistogram (V2K14MovingAffine19.part11[7]) := by
  let r := V2K14MovingAffine19.part11[7]
  let s := (LargeSpectra.data288.complete LargeSpectra.valid288 LargeSpectra.unique288)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2527.groups R2527.strict
  · rw [show r.sourceIndex = 2571 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2527.tape R2527.word (canonical_masks LargeSpectra.data288 LargeSpectra.valid288 LargeSpectra.unique288 LargeSpectra.Tape288.bits LargeSpectra.Tape288.valid) R2527.groups
      R2527.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2527.weights by decide +kernel]
        exact R2527.endpoints_ok) (sorted_of_strict _ R2527.strict)

theorem V2K14GroupRows315_covered : ∀ r ∈ V2K14MovingAffine19.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2520
  · exact row2521
  · exact row2522
  · exact row2523
  · exact row2524
  · exact row2525
  · exact row2526
  · exact row2527

end DistinctCycleLengths.V2K14Moving.GroupChecks
