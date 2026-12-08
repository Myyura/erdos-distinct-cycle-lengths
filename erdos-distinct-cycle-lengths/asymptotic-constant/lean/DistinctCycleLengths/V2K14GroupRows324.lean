module
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2592
public import DistinctCycleLengths.V2K14LargeTape318
public import DistinctCycleLengths.V2K14GroupEvidence2593
public import DistinctCycleLengths.V2K14LargeTape119
public import DistinctCycleLengths.V2K14GroupEvidence2594
public import DistinctCycleLengths.V2K14LargeTape083
public import DistinctCycleLengths.V2K14GroupEvidence2595
public import DistinctCycleLengths.V2K14LargeTape269
public import DistinctCycleLengths.V2K14GroupEvidence2596
public import DistinctCycleLengths.V2K14LargeTape290
public import DistinctCycleLengths.V2K14GroupEvidence2597
public import DistinctCycleLengths.V2K14LargeTape035
public import DistinctCycleLengths.V2K14GroupEvidence2598
public import DistinctCycleLengths.V2K14GroupEvidence2599

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2592 : RowHistogram (V2K14MovingAffine20.part4[0]) := by
  let r := V2K14MovingAffine20.part4[0]
  let s := (LargeSpectra.data318.complete LargeSpectra.valid318 LargeSpectra.unique318)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2592.groups R2592.strict
  · rw [show r.sourceIndex = 2636 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2592.tape R2592.word (canonical_masks LargeSpectra.data318 LargeSpectra.valid318 LargeSpectra.unique318 LargeSpectra.Tape318.bits LargeSpectra.Tape318.valid) R2592.groups
      R2592.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2592.weights by decide +kernel]
        exact R2592.endpoints_ok) (sorted_of_strict _ R2592.strict)

theorem row2593 : RowHistogram (V2K14MovingAffine20.part4[1]) := by
  let r := V2K14MovingAffine20.part4[1]
  let s := (LargeSpectra.data119.complete LargeSpectra.valid119 LargeSpectra.unique119)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2593.groups R2593.strict
  · rw [show r.sourceIndex = 2637 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2593.tape R2593.word (canonical_masks LargeSpectra.data119 LargeSpectra.valid119 LargeSpectra.unique119 LargeSpectra.Tape119.bits LargeSpectra.Tape119.valid) R2593.groups
      R2593.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2593.weights by decide +kernel]
        exact R2593.endpoints_ok) (sorted_of_strict _ R2593.strict)

theorem row2594 : RowHistogram (V2K14MovingAffine20.part4[2]) := by
  let r := V2K14MovingAffine20.part4[2]
  let s := (LargeSpectra.data83.complete LargeSpectra.valid83 LargeSpectra.unique83)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2594.groups R2594.strict
  · rw [show r.sourceIndex = 2638 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2594.tape R2594.word (canonical_masks LargeSpectra.data83 LargeSpectra.valid83 LargeSpectra.unique83 LargeSpectra.Tape083.bits LargeSpectra.Tape083.valid) R2594.groups
      R2594.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2594.weights by decide +kernel]
        exact R2594.endpoints_ok) (sorted_of_strict _ R2594.strict)

theorem row2595 : RowHistogram (V2K14MovingAffine20.part4[3]) := by
  let r := V2K14MovingAffine20.part4[3]
  let s := (LargeSpectra.data269.complete LargeSpectra.valid269 LargeSpectra.unique269)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2595.groups R2595.strict
  · rw [show r.sourceIndex = 2639 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2595.tape R2595.word (canonical_masks LargeSpectra.data269 LargeSpectra.valid269 LargeSpectra.unique269 LargeSpectra.Tape269.bits LargeSpectra.Tape269.valid) R2595.groups
      R2595.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2595.weights by decide +kernel]
        exact R2595.endpoints_ok) (sorted_of_strict _ R2595.strict)

theorem row2596 : RowHistogram (V2K14MovingAffine20.part4[4]) := by
  let r := V2K14MovingAffine20.part4[4]
  let s := (LargeSpectra.data290.complete LargeSpectra.valid290 LargeSpectra.unique290)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2596.groups R2596.strict
  · rw [show r.sourceIndex = 2640 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2596.tape R2596.word (canonical_masks LargeSpectra.data290 LargeSpectra.valid290 LargeSpectra.unique290 LargeSpectra.Tape290.bits LargeSpectra.Tape290.valid) R2596.groups
      R2596.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2596.weights by decide +kernel]
        exact R2596.endpoints_ok) (sorted_of_strict _ R2596.strict)

theorem row2597 : RowHistogram (V2K14MovingAffine20.part4[5]) := by
  let r := V2K14MovingAffine20.part4[5]
  let s := (LargeSpectra.data35.complete LargeSpectra.valid35 LargeSpectra.unique35)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2597.groups R2597.strict
  · rw [show r.sourceIndex = 2641 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2597.tape R2597.word (canonical_masks LargeSpectra.data35 LargeSpectra.valid35 LargeSpectra.unique35 LargeSpectra.Tape035.bits LargeSpectra.Tape035.valid) R2597.groups
      R2597.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2597.weights by decide +kernel]
        exact R2597.endpoints_ok) (sorted_of_strict _ R2597.strict)

theorem row2598 : RowHistogram (V2K14MovingAffine20.part4[6]) := by
  let r := V2K14MovingAffine20.part4[6]
  let s := (LargeSpectra.data318.complete LargeSpectra.valid318 LargeSpectra.unique318)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2598.groups R2598.strict
  · rw [show r.sourceIndex = 2642 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2598.tape R2598.word (canonical_masks LargeSpectra.data318 LargeSpectra.valid318 LargeSpectra.unique318 LargeSpectra.Tape318.bits LargeSpectra.Tape318.valid) R2598.groups
      R2598.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2598.weights by decide +kernel]
        exact R2598.endpoints_ok) (sorted_of_strict _ R2598.strict)

theorem row2599 : RowHistogram (V2K14MovingAffine20.part4[7]) := by
  let r := V2K14MovingAffine20.part4[7]
  let s := (LargeSpectra.data290.complete LargeSpectra.valid290 LargeSpectra.unique290)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2599.groups R2599.strict
  · rw [show r.sourceIndex = 2643 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2599.tape R2599.word (canonical_masks LargeSpectra.data290 LargeSpectra.valid290 LargeSpectra.unique290 LargeSpectra.Tape290.bits LargeSpectra.Tape290.valid) R2599.groups
      R2599.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2599.weights by decide +kernel]
        exact R2599.endpoints_ok) (sorted_of_strict _ R2599.strict)

theorem V2K14GroupRows324_covered : ∀ r ∈ V2K14MovingAffine20.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2592
  · exact row2593
  · exact row2594
  · exact row2595
  · exact row2596
  · exact row2597
  · exact row2598
  · exact row2599

end DistinctCycleLengths.V2K14Moving.GroupChecks
