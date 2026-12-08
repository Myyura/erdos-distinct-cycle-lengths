module
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2568
public import DistinctCycleLengths.V2K14MidShape128
public import DistinctCycleLengths.V2K14GroupEvidence2569
public import DistinctCycleLengths.V2K14LargeTape099
public import DistinctCycleLengths.V2K14GroupEvidence2570
public import DistinctCycleLengths.V2K14GroupEvidence2571
public import DistinctCycleLengths.V2K14LargeTape183
public import DistinctCycleLengths.V2K14GroupEvidence2572
public import DistinctCycleLengths.V2K14LargeTape289
public import DistinctCycleLengths.V2K14GroupEvidence2573
public import DistinctCycleLengths.V2K14LargeTape179
public import DistinctCycleLengths.V2K14GroupEvidence2574
public import DistinctCycleLengths.V2K14LargeTape291
public import DistinctCycleLengths.V2K14GroupEvidence2575

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2568 : RowHistogram (V2K14MovingAffine20.part1[0]) := by
  let r := V2K14MovingAffine20.part1[0]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2568.groups R2568.strict
  · rw [show r.sourceIndex = 2612 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2568.tape R2568.word (explicit_masks _) R2568.groups
      R2568.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2568.weights by decide +kernel]
        exact R2568.endpoints_ok) (sorted_of_strict _ R2568.strict)

theorem row2569 : RowHistogram (V2K14MovingAffine20.part1[1]) := by
  let r := V2K14MovingAffine20.part1[1]
  let s := (LargeSpectra.data99.complete LargeSpectra.valid99 LargeSpectra.unique99)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2569.groups R2569.strict
  · rw [show r.sourceIndex = 2613 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2569.tape R2569.word (canonical_masks LargeSpectra.data99 LargeSpectra.valid99 LargeSpectra.unique99 LargeSpectra.Tape099.bits LargeSpectra.Tape099.valid) R2569.groups
      R2569.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2569.weights by decide +kernel]
        exact R2569.endpoints_ok) (sorted_of_strict _ R2569.strict)

theorem row2570 : RowHistogram (V2K14MovingAffine20.part1[2]) := by
  let r := V2K14MovingAffine20.part1[2]
  let s := (LargeSpectra.data99.complete LargeSpectra.valid99 LargeSpectra.unique99)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2570.groups R2570.strict
  · rw [show r.sourceIndex = 2614 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2570.tape R2570.word (canonical_masks LargeSpectra.data99 LargeSpectra.valid99 LargeSpectra.unique99 LargeSpectra.Tape099.bits LargeSpectra.Tape099.valid) R2570.groups
      R2570.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2570.weights by decide +kernel]
        exact R2570.endpoints_ok) (sorted_of_strict _ R2570.strict)

theorem row2571 : RowHistogram (V2K14MovingAffine20.part1[3]) := by
  let r := V2K14MovingAffine20.part1[3]
  let s := (LargeSpectra.data183.complete LargeSpectra.valid183 LargeSpectra.unique183)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2571.groups R2571.strict
  · rw [show r.sourceIndex = 2615 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2571.tape R2571.word (canonical_masks LargeSpectra.data183 LargeSpectra.valid183 LargeSpectra.unique183 LargeSpectra.Tape183.bits LargeSpectra.Tape183.valid) R2571.groups
      R2571.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2571.weights by decide +kernel]
        exact R2571.endpoints_ok) (sorted_of_strict _ R2571.strict)

theorem row2572 : RowHistogram (V2K14MovingAffine20.part1[4]) := by
  let r := V2K14MovingAffine20.part1[4]
  let s := (LargeSpectra.data289.complete LargeSpectra.valid289 LargeSpectra.unique289)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2572.groups R2572.strict
  · rw [show r.sourceIndex = 2616 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2572.tape R2572.word (canonical_masks LargeSpectra.data289 LargeSpectra.valid289 LargeSpectra.unique289 LargeSpectra.Tape289.bits LargeSpectra.Tape289.valid) R2572.groups
      R2572.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2572.weights by decide +kernel]
        exact R2572.endpoints_ok) (sorted_of_strict _ R2572.strict)

theorem row2573 : RowHistogram (V2K14MovingAffine20.part1[5]) := by
  let r := V2K14MovingAffine20.part1[5]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2573.groups R2573.strict
  · rw [show r.sourceIndex = 2617 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2573.tape R2573.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2573.groups
      R2573.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2573.weights by decide +kernel]
        exact R2573.endpoints_ok) (sorted_of_strict _ R2573.strict)

theorem row2574 : RowHistogram (V2K14MovingAffine20.part1[6]) := by
  let r := V2K14MovingAffine20.part1[6]
  let s := (LargeSpectra.data291.complete LargeSpectra.valid291 LargeSpectra.unique291)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2574.groups R2574.strict
  · rw [show r.sourceIndex = 2618 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2574.tape R2574.word (canonical_masks LargeSpectra.data291 LargeSpectra.valid291 LargeSpectra.unique291 LargeSpectra.Tape291.bits LargeSpectra.Tape291.valid) R2574.groups
      R2574.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2574.weights by decide +kernel]
        exact R2574.endpoints_ok) (sorted_of_strict _ R2574.strict)

theorem row2575 : RowHistogram (V2K14MovingAffine20.part1[7]) := by
  let r := V2K14MovingAffine20.part1[7]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2575.groups R2575.strict
  · rw [show r.sourceIndex = 2619 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2575.tape R2575.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2575.groups
      R2575.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2575.weights by decide +kernel]
        exact R2575.endpoints_ok) (sorted_of_strict _ R2575.strict)

theorem V2K14GroupRows321_covered : ∀ r ∈ V2K14MovingAffine20.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2568
  · exact row2569
  · exact row2570
  · exact row2571
  · exact row2572
  · exact row2573
  · exact row2574
  · exact row2575

end DistinctCycleLengths.V2K14Moving.GroupChecks
