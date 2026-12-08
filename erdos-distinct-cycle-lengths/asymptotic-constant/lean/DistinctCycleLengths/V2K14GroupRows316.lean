module
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2528
public import DistinctCycleLengths.V2K14LargeTape264
public import DistinctCycleLengths.V2K14GroupEvidence2529
public import DistinctCycleLengths.V2K14LargeTape344
public import DistinctCycleLengths.V2K14GroupEvidence2530
public import DistinctCycleLengths.V2K14LargeTape269
public import DistinctCycleLengths.V2K14GroupEvidence2531
public import DistinctCycleLengths.V2K14LargeTape134
public import DistinctCycleLengths.V2K14GroupEvidence2532
public import DistinctCycleLengths.V2K14LargeTape337
public import DistinctCycleLengths.V2K14GroupEvidence2533
public import DistinctCycleLengths.V2K14LargeTape243
public import DistinctCycleLengths.V2K14GroupEvidence2534
public import DistinctCycleLengths.V2K14LargeTape147
public import DistinctCycleLengths.V2K14GroupEvidence2535
public import DistinctCycleLengths.V2K14LargeTape268

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2528 : RowHistogram (V2K14MovingAffine19.part12[0]) := by
  let r := V2K14MovingAffine19.part12[0]
  let s := (LargeSpectra.data264.complete LargeSpectra.valid264 LargeSpectra.unique264)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2528.groups R2528.strict
  · rw [show r.sourceIndex = 2572 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2528.tape R2528.word (canonical_masks LargeSpectra.data264 LargeSpectra.valid264 LargeSpectra.unique264 LargeSpectra.Tape264.bits LargeSpectra.Tape264.valid) R2528.groups
      R2528.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2528.weights by decide +kernel]
        exact R2528.endpoints_ok) (sorted_of_strict _ R2528.strict)

theorem row2529 : RowHistogram (V2K14MovingAffine19.part12[1]) := by
  let r := V2K14MovingAffine19.part12[1]
  let s := (LargeSpectra.data344.complete LargeSpectra.valid344 LargeSpectra.unique344)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2529.groups R2529.strict
  · rw [show r.sourceIndex = 2573 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 4096 R2529.tape R2529.word (canonical_masks LargeSpectra.data344 LargeSpectra.valid344 LargeSpectra.unique344 LargeSpectra.Tape344.bits LargeSpectra.Tape344.valid) R2529.groups
      R2529.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2529.weights by decide +kernel]
        exact R2529.endpoints_ok) (sorted_of_strict _ R2529.strict)

theorem row2530 : RowHistogram (V2K14MovingAffine19.part12[2]) := by
  let r := V2K14MovingAffine19.part12[2]
  let s := (LargeSpectra.data269.complete LargeSpectra.valid269 LargeSpectra.unique269)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2530.groups R2530.strict
  · rw [show r.sourceIndex = 2574 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2530.tape R2530.word (canonical_masks LargeSpectra.data269 LargeSpectra.valid269 LargeSpectra.unique269 LargeSpectra.Tape269.bits LargeSpectra.Tape269.valid) R2530.groups
      R2530.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2530.weights by decide +kernel]
        exact R2530.endpoints_ok) (sorted_of_strict _ R2530.strict)

theorem row2531 : RowHistogram (V2K14MovingAffine19.part12[3]) := by
  let r := V2K14MovingAffine19.part12[3]
  let s := (LargeSpectra.data134.complete LargeSpectra.valid134 LargeSpectra.unique134)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2531.groups R2531.strict
  · rw [show r.sourceIndex = 2575 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2531.tape R2531.word (canonical_masks LargeSpectra.data134 LargeSpectra.valid134 LargeSpectra.unique134 LargeSpectra.Tape134.bits LargeSpectra.Tape134.valid) R2531.groups
      R2531.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2531.weights by decide +kernel]
        exact R2531.endpoints_ok) (sorted_of_strict _ R2531.strict)

theorem row2532 : RowHistogram (V2K14MovingAffine19.part12[4]) := by
  let r := V2K14MovingAffine19.part12[4]
  let s := (LargeSpectra.data337.complete LargeSpectra.valid337 LargeSpectra.unique337)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2532.groups R2532.strict
  · rw [show r.sourceIndex = 2576 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2532.tape R2532.word (canonical_masks LargeSpectra.data337 LargeSpectra.valid337 LargeSpectra.unique337 LargeSpectra.Tape337.bits LargeSpectra.Tape337.valid) R2532.groups
      R2532.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2532.weights by decide +kernel]
        exact R2532.endpoints_ok) (sorted_of_strict _ R2532.strict)

theorem row2533 : RowHistogram (V2K14MovingAffine19.part12[5]) := by
  let r := V2K14MovingAffine19.part12[5]
  let s := (LargeSpectra.data243.complete LargeSpectra.valid243 LargeSpectra.unique243)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2533.groups R2533.strict
  · rw [show r.sourceIndex = 2577 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2533.tape R2533.word (canonical_masks LargeSpectra.data243 LargeSpectra.valid243 LargeSpectra.unique243 LargeSpectra.Tape243.bits LargeSpectra.Tape243.valid) R2533.groups
      R2533.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2533.weights by decide +kernel]
        exact R2533.endpoints_ok) (sorted_of_strict _ R2533.strict)

theorem row2534 : RowHistogram (V2K14MovingAffine19.part12[6]) := by
  let r := V2K14MovingAffine19.part12[6]
  let s := (LargeSpectra.data147.complete LargeSpectra.valid147 LargeSpectra.unique147)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2534.groups R2534.strict
  · rw [show r.sourceIndex = 2578 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2534.tape R2534.word (canonical_masks LargeSpectra.data147 LargeSpectra.valid147 LargeSpectra.unique147 LargeSpectra.Tape147.bits LargeSpectra.Tape147.valid) R2534.groups
      R2534.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2534.weights by decide +kernel]
        exact R2534.endpoints_ok) (sorted_of_strict _ R2534.strict)

theorem row2535 : RowHistogram (V2K14MovingAffine19.part12[7]) := by
  let r := V2K14MovingAffine19.part12[7]
  let s := (LargeSpectra.data268.complete LargeSpectra.valid268 LargeSpectra.unique268)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2535.groups R2535.strict
  · rw [show r.sourceIndex = 2579 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2535.tape R2535.word (canonical_masks LargeSpectra.data268 LargeSpectra.valid268 LargeSpectra.unique268 LargeSpectra.Tape268.bits LargeSpectra.Tape268.valid) R2535.groups
      R2535.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2535.weights by decide +kernel]
        exact R2535.endpoints_ok) (sorted_of_strict _ R2535.strict)

theorem V2K14GroupRows316_covered : ∀ r ∈ V2K14MovingAffine19.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2528
  · exact row2529
  · exact row2530
  · exact row2531
  · exact row2532
  · exact row2533
  · exact row2534
  · exact row2535

end DistinctCycleLengths.V2K14Moving.GroupChecks
