module
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2616
public import DistinctCycleLengths.V2K14LargeTape287
public import DistinctCycleLengths.V2K14GroupEvidence2617
public import DistinctCycleLengths.V2K14LargeTape336
public import DistinctCycleLengths.V2K14GroupEvidence2618
public import DistinctCycleLengths.V2K14LargeTape308
public import DistinctCycleLengths.V2K14GroupEvidence2619
public import DistinctCycleLengths.V2K14LargeTape341
public import DistinctCycleLengths.V2K14GroupEvidence2620
public import DistinctCycleLengths.V2K14LargeTape342
public import DistinctCycleLengths.V2K14GroupEvidence2621
public import DistinctCycleLengths.V2K14LargeTape307
public import DistinctCycleLengths.V2K14GroupEvidence2622
public import DistinctCycleLengths.V2K14GroupEvidence2623
public import DistinctCycleLengths.V2K14LargeTape051

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2616 : RowHistogram (V2K14MovingAffine20.part7[0]) := by
  let r := V2K14MovingAffine20.part7[0]
  let s := (LargeSpectra.data287.complete LargeSpectra.valid287 LargeSpectra.unique287)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2616.groups R2616.strict
  · rw [show r.sourceIndex = 2660 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2616.tape R2616.word (canonical_masks LargeSpectra.data287 LargeSpectra.valid287 LargeSpectra.unique287 LargeSpectra.Tape287.bits LargeSpectra.Tape287.valid) R2616.groups
      R2616.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2616.weights by decide +kernel]
        exact R2616.endpoints_ok) (sorted_of_strict _ R2616.strict)

theorem row2617 : RowHistogram (V2K14MovingAffine20.part7[1]) := by
  let r := V2K14MovingAffine20.part7[1]
  let s := (LargeSpectra.data336.complete LargeSpectra.valid336 LargeSpectra.unique336)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2617.groups R2617.strict
  · rw [show r.sourceIndex = 2661 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2617.tape R2617.word (canonical_masks LargeSpectra.data336 LargeSpectra.valid336 LargeSpectra.unique336 LargeSpectra.Tape336.bits LargeSpectra.Tape336.valid) R2617.groups
      R2617.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2617.weights by decide +kernel]
        exact R2617.endpoints_ok) (sorted_of_strict _ R2617.strict)

theorem row2618 : RowHistogram (V2K14MovingAffine20.part7[2]) := by
  let r := V2K14MovingAffine20.part7[2]
  let s := (LargeSpectra.data308.complete LargeSpectra.valid308 LargeSpectra.unique308)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2618.groups R2618.strict
  · rw [show r.sourceIndex = 2662 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2618.tape R2618.word (canonical_masks LargeSpectra.data308 LargeSpectra.valid308 LargeSpectra.unique308 LargeSpectra.Tape308.bits LargeSpectra.Tape308.valid) R2618.groups
      R2618.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2618.weights by decide +kernel]
        exact R2618.endpoints_ok) (sorted_of_strict _ R2618.strict)

theorem row2619 : RowHistogram (V2K14MovingAffine20.part7[3]) := by
  let r := V2K14MovingAffine20.part7[3]
  let s := (LargeSpectra.data341.complete LargeSpectra.valid341 LargeSpectra.unique341)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2619.groups R2619.strict
  · rw [show r.sourceIndex = 2663 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 4096 R2619.tape R2619.word (canonical_masks LargeSpectra.data341 LargeSpectra.valid341 LargeSpectra.unique341 LargeSpectra.Tape341.bits LargeSpectra.Tape341.valid) R2619.groups
      R2619.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2619.weights by decide +kernel]
        exact R2619.endpoints_ok) (sorted_of_strict _ R2619.strict)

theorem row2620 : RowHistogram (V2K14MovingAffine20.part7[4]) := by
  let r := V2K14MovingAffine20.part7[4]
  let s := (LargeSpectra.data342.complete LargeSpectra.valid342 LargeSpectra.unique342)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2620.groups R2620.strict
  · rw [show r.sourceIndex = 2664 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 4096 R2620.tape R2620.word (canonical_masks LargeSpectra.data342 LargeSpectra.valid342 LargeSpectra.unique342 LargeSpectra.Tape342.bits LargeSpectra.Tape342.valid) R2620.groups
      R2620.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2620.weights by decide +kernel]
        exact R2620.endpoints_ok) (sorted_of_strict _ R2620.strict)

theorem row2621 : RowHistogram (V2K14MovingAffine20.part7[5]) := by
  let r := V2K14MovingAffine20.part7[5]
  let s := (LargeSpectra.data307.complete LargeSpectra.valid307 LargeSpectra.unique307)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2621.groups R2621.strict
  · rw [show r.sourceIndex = 2665 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2621.tape R2621.word (canonical_masks LargeSpectra.data307 LargeSpectra.valid307 LargeSpectra.unique307 LargeSpectra.Tape307.bits LargeSpectra.Tape307.valid) R2621.groups
      R2621.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2621.weights by decide +kernel]
        exact R2621.endpoints_ok) (sorted_of_strict _ R2621.strict)

theorem row2622 : RowHistogram (V2K14MovingAffine20.part7[6]) := by
  let r := V2K14MovingAffine20.part7[6]
  let s := (LargeSpectra.data307.complete LargeSpectra.valid307 LargeSpectra.unique307)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2622.groups R2622.strict
  · rw [show r.sourceIndex = 2666 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2622.tape R2622.word (canonical_masks LargeSpectra.data307 LargeSpectra.valid307 LargeSpectra.unique307 LargeSpectra.Tape307.bits LargeSpectra.Tape307.valid) R2622.groups
      R2622.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2622.weights by decide +kernel]
        exact R2622.endpoints_ok) (sorted_of_strict _ R2622.strict)

theorem row2623 : RowHistogram (V2K14MovingAffine20.part7[7]) := by
  let r := V2K14MovingAffine20.part7[7]
  let s := (LargeSpectra.data51.complete LargeSpectra.valid51 LargeSpectra.unique51)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2623.groups R2623.strict
  · rw [show r.sourceIndex = 2667 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2623.tape R2623.word (canonical_masks LargeSpectra.data51 LargeSpectra.valid51 LargeSpectra.unique51 LargeSpectra.Tape051.bits LargeSpectra.Tape051.valid) R2623.groups
      R2623.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2623.weights by decide +kernel]
        exact R2623.endpoints_ok) (sorted_of_strict _ R2623.strict)

theorem V2K14GroupRows327_covered : ∀ r ∈ V2K14MovingAffine20.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2616
  · exact row2617
  · exact row2618
  · exact row2619
  · exact row2620
  · exact row2621
  · exact row2622
  · exact row2623

end DistinctCycleLengths.V2K14Moving.GroupChecks
