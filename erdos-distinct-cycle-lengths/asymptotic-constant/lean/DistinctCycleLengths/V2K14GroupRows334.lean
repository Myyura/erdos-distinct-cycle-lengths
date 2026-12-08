module
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2672
public import DistinctCycleLengths.V2K14LargeTape375
public import DistinctCycleLengths.V2K14GroupEvidence2673
public import DistinctCycleLengths.V2K14LargeTape371
public import DistinctCycleLengths.V2K14GroupEvidence2674
public import DistinctCycleLengths.V2K14LargeTape384
public import DistinctCycleLengths.V2K14GroupEvidence2675
public import DistinctCycleLengths.V2K14LargeTape369
public import DistinctCycleLengths.V2K14GroupEvidence2676
public import DistinctCycleLengths.V2K14LargeTape378
public import DistinctCycleLengths.V2K14GroupEvidence2677
public import DistinctCycleLengths.V2K14LargeTape383
public import DistinctCycleLengths.V2K14GroupEvidence2678
public import DistinctCycleLengths.V2K14LargeTape370
public import DistinctCycleLengths.V2K14GroupEvidence2679
public import DistinctCycleLengths.V2K14LargeTape387

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2672 : RowHistogram (V2K14MovingAffine20.part14[0]) := by
  let r := V2K14MovingAffine20.part14[0]
  let s := (LargeSpectra.data375.complete LargeSpectra.valid375 LargeSpectra.unique375)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2672.groups R2672.strict
  · rw [show r.sourceIndex = 2716 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 16384 R2672.tape R2672.word (canonical_masks LargeSpectra.data375 LargeSpectra.valid375 LargeSpectra.unique375 LargeSpectra.Tape375.bits LargeSpectra.Tape375.valid) R2672.groups
      R2672.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2672.weights by decide +kernel]
        exact R2672.endpoints_ok) (sorted_of_strict _ R2672.strict)

theorem row2673 : RowHistogram (V2K14MovingAffine20.part14[1]) := by
  let r := V2K14MovingAffine20.part14[1]
  let s := (LargeSpectra.data371.complete LargeSpectra.valid371 LargeSpectra.unique371)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2673.groups R2673.strict
  · rw [show r.sourceIndex = 2717 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 16384 R2673.tape R2673.word (canonical_masks LargeSpectra.data371 LargeSpectra.valid371 LargeSpectra.unique371 LargeSpectra.Tape371.bits LargeSpectra.Tape371.valid) R2673.groups
      R2673.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2673.weights by decide +kernel]
        exact R2673.endpoints_ok) (sorted_of_strict _ R2673.strict)

theorem row2674 : RowHistogram (V2K14MovingAffine20.part14[2]) := by
  let r := V2K14MovingAffine20.part14[2]
  let s := (LargeSpectra.data384.complete LargeSpectra.valid384 LargeSpectra.unique384)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2674.groups R2674.strict
  · rw [show r.sourceIndex = 2718 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 16384 R2674.tape R2674.word (canonical_masks LargeSpectra.data384 LargeSpectra.valid384 LargeSpectra.unique384 LargeSpectra.Tape384.bits LargeSpectra.Tape384.valid) R2674.groups
      R2674.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2674.weights by decide +kernel]
        exact R2674.endpoints_ok) (sorted_of_strict _ R2674.strict)

theorem row2675 : RowHistogram (V2K14MovingAffine20.part14[3]) := by
  let r := V2K14MovingAffine20.part14[3]
  let s := (LargeSpectra.data369.complete LargeSpectra.valid369 LargeSpectra.unique369)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2675.groups R2675.strict
  · rw [show r.sourceIndex = 2719 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 16384 R2675.tape R2675.word (canonical_masks LargeSpectra.data369 LargeSpectra.valid369 LargeSpectra.unique369 LargeSpectra.Tape369.bits LargeSpectra.Tape369.valid) R2675.groups
      R2675.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2675.weights by decide +kernel]
        exact R2675.endpoints_ok) (sorted_of_strict _ R2675.strict)

theorem row2676 : RowHistogram (V2K14MovingAffine20.part14[4]) := by
  let r := V2K14MovingAffine20.part14[4]
  let s := (LargeSpectra.data378.complete LargeSpectra.valid378 LargeSpectra.unique378)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2676.groups R2676.strict
  · rw [show r.sourceIndex = 2720 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 16384 R2676.tape R2676.word (canonical_masks LargeSpectra.data378 LargeSpectra.valid378 LargeSpectra.unique378 LargeSpectra.Tape378.bits LargeSpectra.Tape378.valid) R2676.groups
      R2676.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2676.weights by decide +kernel]
        exact R2676.endpoints_ok) (sorted_of_strict _ R2676.strict)

theorem row2677 : RowHistogram (V2K14MovingAffine20.part14[5]) := by
  let r := V2K14MovingAffine20.part14[5]
  let s := (LargeSpectra.data383.complete LargeSpectra.valid383 LargeSpectra.unique383)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2677.groups R2677.strict
  · rw [show r.sourceIndex = 2721 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 16384 R2677.tape R2677.word (canonical_masks LargeSpectra.data383 LargeSpectra.valid383 LargeSpectra.unique383 LargeSpectra.Tape383.bits LargeSpectra.Tape383.valid) R2677.groups
      R2677.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2677.weights by decide +kernel]
        exact R2677.endpoints_ok) (sorted_of_strict _ R2677.strict)

theorem row2678 : RowHistogram (V2K14MovingAffine20.part14[6]) := by
  let r := V2K14MovingAffine20.part14[6]
  let s := (LargeSpectra.data370.complete LargeSpectra.valid370 LargeSpectra.unique370)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2678.groups R2678.strict
  · rw [show r.sourceIndex = 2722 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 16384 R2678.tape R2678.word (canonical_masks LargeSpectra.data370 LargeSpectra.valid370 LargeSpectra.unique370 LargeSpectra.Tape370.bits LargeSpectra.Tape370.valid) R2678.groups
      R2678.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2678.weights by decide +kernel]
        exact R2678.endpoints_ok) (sorted_of_strict _ R2678.strict)

theorem row2679 : RowHistogram (V2K14MovingAffine20.part14[7]) := by
  let r := V2K14MovingAffine20.part14[7]
  let s := (LargeSpectra.data387.complete LargeSpectra.valid387 LargeSpectra.unique387)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2679.groups R2679.strict
  · rw [show r.sourceIndex = 2723 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 16384 R2679.tape R2679.word (canonical_masks LargeSpectra.data387 LargeSpectra.valid387 LargeSpectra.unique387 LargeSpectra.Tape387.bits LargeSpectra.Tape387.valid) R2679.groups
      R2679.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2679.weights by decide +kernel]
        exact R2679.endpoints_ok) (sorted_of_strict _ R2679.strict)

theorem V2K14GroupRows334_covered : ∀ r ∈ V2K14MovingAffine20.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2672
  · exact row2673
  · exact row2674
  · exact row2675
  · exact row2676
  · exact row2677
  · exact row2678
  · exact row2679

end DistinctCycleLengths.V2K14Moving.GroupChecks
