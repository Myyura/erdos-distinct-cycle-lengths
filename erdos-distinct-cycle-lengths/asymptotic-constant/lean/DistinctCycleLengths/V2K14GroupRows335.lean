module
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2680
public import DistinctCycleLengths.V2K14LargeTape376
public import DistinctCycleLengths.V2K14GroupEvidence2681
public import DistinctCycleLengths.V2K14LargeTape355
public import DistinctCycleLengths.V2K14GroupEvidence2682
public import DistinctCycleLengths.V2K14LargeTape360
public import DistinctCycleLengths.V2K14GroupEvidence2683
public import DistinctCycleLengths.V2K14LargeTape361
public import DistinctCycleLengths.V2K14GroupEvidence2684
public import DistinctCycleLengths.V2K14LargeTape354
public import DistinctCycleLengths.V2K14GroupEvidence2685
public import DistinctCycleLengths.V2K14LargeTape356
public import DistinctCycleLengths.V2K14GroupEvidence2686
public import DistinctCycleLengths.V2K14LargeTape363
public import DistinctCycleLengths.V2K14GroupEvidence2687
public import DistinctCycleLengths.V2K14LargeTape362

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2680 : RowHistogram (V2K14MovingAffine20.part15[0]) := by
  let r := V2K14MovingAffine20.part15[0]
  let s := (LargeSpectra.data376.complete LargeSpectra.valid376 LargeSpectra.unique376)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2680.groups R2680.strict
  · rw [show r.sourceIndex = 2724 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 16384 R2680.tape R2680.word (canonical_masks LargeSpectra.data376 LargeSpectra.valid376 LargeSpectra.unique376 LargeSpectra.Tape376.bits LargeSpectra.Tape376.valid) R2680.groups
      R2680.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2680.weights by decide +kernel]
        exact R2680.endpoints_ok) (sorted_of_strict _ R2680.strict)

theorem row2681 : RowHistogram (V2K14MovingAffine20.part15[1]) := by
  let r := V2K14MovingAffine20.part15[1]
  let s := (LargeSpectra.data355.complete LargeSpectra.valid355 LargeSpectra.unique355)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2681.groups R2681.strict
  · rw [show r.sourceIndex = 2725 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 8192 R2681.tape R2681.word (canonical_masks LargeSpectra.data355 LargeSpectra.valid355 LargeSpectra.unique355 LargeSpectra.Tape355.bits LargeSpectra.Tape355.valid) R2681.groups
      R2681.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2681.weights by decide +kernel]
        exact R2681.endpoints_ok) (sorted_of_strict _ R2681.strict)

theorem row2682 : RowHistogram (V2K14MovingAffine20.part15[2]) := by
  let r := V2K14MovingAffine20.part15[2]
  let s := (LargeSpectra.data360.complete LargeSpectra.valid360 LargeSpectra.unique360)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2682.groups R2682.strict
  · rw [show r.sourceIndex = 2726 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 8192 R2682.tape R2682.word (canonical_masks LargeSpectra.data360 LargeSpectra.valid360 LargeSpectra.unique360 LargeSpectra.Tape360.bits LargeSpectra.Tape360.valid) R2682.groups
      R2682.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2682.weights by decide +kernel]
        exact R2682.endpoints_ok) (sorted_of_strict _ R2682.strict)

theorem row2683 : RowHistogram (V2K14MovingAffine20.part15[3]) := by
  let r := V2K14MovingAffine20.part15[3]
  let s := (LargeSpectra.data361.complete LargeSpectra.valid361 LargeSpectra.unique361)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2683.groups R2683.strict
  · rw [show r.sourceIndex = 2727 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 8192 R2683.tape R2683.word (canonical_masks LargeSpectra.data361 LargeSpectra.valid361 LargeSpectra.unique361 LargeSpectra.Tape361.bits LargeSpectra.Tape361.valid) R2683.groups
      R2683.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2683.weights by decide +kernel]
        exact R2683.endpoints_ok) (sorted_of_strict _ R2683.strict)

theorem row2684 : RowHistogram (V2K14MovingAffine20.part15[4]) := by
  let r := V2K14MovingAffine20.part15[4]
  let s := (LargeSpectra.data354.complete LargeSpectra.valid354 LargeSpectra.unique354)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2684.groups R2684.strict
  · rw [show r.sourceIndex = 2728 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 8192 R2684.tape R2684.word (canonical_masks LargeSpectra.data354 LargeSpectra.valid354 LargeSpectra.unique354 LargeSpectra.Tape354.bits LargeSpectra.Tape354.valid) R2684.groups
      R2684.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2684.weights by decide +kernel]
        exact R2684.endpoints_ok) (sorted_of_strict _ R2684.strict)

theorem row2685 : RowHistogram (V2K14MovingAffine20.part15[5]) := by
  let r := V2K14MovingAffine20.part15[5]
  let s := (LargeSpectra.data356.complete LargeSpectra.valid356 LargeSpectra.unique356)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2685.groups R2685.strict
  · rw [show r.sourceIndex = 2729 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 8192 R2685.tape R2685.word (canonical_masks LargeSpectra.data356 LargeSpectra.valid356 LargeSpectra.unique356 LargeSpectra.Tape356.bits LargeSpectra.Tape356.valid) R2685.groups
      R2685.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2685.weights by decide +kernel]
        exact R2685.endpoints_ok) (sorted_of_strict _ R2685.strict)

theorem row2686 : RowHistogram (V2K14MovingAffine20.part15[6]) := by
  let r := V2K14MovingAffine20.part15[6]
  let s := (LargeSpectra.data363.complete LargeSpectra.valid363 LargeSpectra.unique363)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2686.groups R2686.strict
  · rw [show r.sourceIndex = 2730 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 8192 R2686.tape R2686.word (canonical_masks LargeSpectra.data363 LargeSpectra.valid363 LargeSpectra.unique363 LargeSpectra.Tape363.bits LargeSpectra.Tape363.valid) R2686.groups
      R2686.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2686.weights by decide +kernel]
        exact R2686.endpoints_ok) (sorted_of_strict _ R2686.strict)

theorem row2687 : RowHistogram (V2K14MovingAffine20.part15[7]) := by
  let r := V2K14MovingAffine20.part15[7]
  let s := (LargeSpectra.data362.complete LargeSpectra.valid362 LargeSpectra.unique362)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2687.groups R2687.strict
  · rw [show r.sourceIndex = 2731 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 8192 R2687.tape R2687.word (canonical_masks LargeSpectra.data362 LargeSpectra.valid362 LargeSpectra.unique362 LargeSpectra.Tape362.bits LargeSpectra.Tape362.valid) R2687.groups
      R2687.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2687.weights by decide +kernel]
        exact R2687.endpoints_ok) (sorted_of_strict _ R2687.strict)

theorem V2K14GroupRows335_covered : ∀ r ∈ V2K14MovingAffine20.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2680
  · exact row2681
  · exact row2682
  · exact row2683
  · exact row2684
  · exact row2685
  · exact row2686
  · exact row2687

end DistinctCycleLengths.V2K14Moving.GroupChecks
