module
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2576
public import DistinctCycleLengths.V2K14LargeTape179
public import DistinctCycleLengths.V2K14GroupEvidence2577
public import DistinctCycleLengths.V2K14LargeTape273
public import DistinctCycleLengths.V2K14GroupEvidence2578
public import DistinctCycleLengths.V2K14LargeTape069
public import DistinctCycleLengths.V2K14GroupEvidence2579
public import DistinctCycleLengths.V2K14LargeTape290
public import DistinctCycleLengths.V2K14GroupEvidence2580
public import DistinctCycleLengths.V2K14LargeTape130
public import DistinctCycleLengths.V2K14GroupEvidence2581
public import DistinctCycleLengths.V2K14LargeTape279
public import DistinctCycleLengths.V2K14GroupEvidence2582
public import DistinctCycleLengths.V2K14LargeTape289
public import DistinctCycleLengths.V2K14GroupEvidence2583

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2576 : RowHistogram (V2K14MovingAffine20.part2[0]) := by
  let r := V2K14MovingAffine20.part2[0]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2576.groups R2576.strict
  · rw [show r.sourceIndex = 2620 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2576.tape R2576.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2576.groups
      R2576.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2576.weights by decide +kernel]
        exact R2576.endpoints_ok) (sorted_of_strict _ R2576.strict)

theorem row2577 : RowHistogram (V2K14MovingAffine20.part2[1]) := by
  let r := V2K14MovingAffine20.part2[1]
  let s := (LargeSpectra.data273.complete LargeSpectra.valid273 LargeSpectra.unique273)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2577.groups R2577.strict
  · rw [show r.sourceIndex = 2621 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2577.tape R2577.word (canonical_masks LargeSpectra.data273 LargeSpectra.valid273 LargeSpectra.unique273 LargeSpectra.Tape273.bits LargeSpectra.Tape273.valid) R2577.groups
      R2577.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R2577.weights by decide +kernel]
        exact R2577.endpoints_ok) (sorted_of_strict _ R2577.strict)

theorem row2578 : RowHistogram (V2K14MovingAffine20.part2[2]) := by
  let r := V2K14MovingAffine20.part2[2]
  let s := (LargeSpectra.data69.complete LargeSpectra.valid69 LargeSpectra.unique69)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2578.groups R2578.strict
  · rw [show r.sourceIndex = 2622 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2578.tape R2578.word (canonical_masks LargeSpectra.data69 LargeSpectra.valid69 LargeSpectra.unique69 LargeSpectra.Tape069.bits LargeSpectra.Tape069.valid) R2578.groups
      R2578.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2578.weights by decide +kernel]
        exact R2578.endpoints_ok) (sorted_of_strict _ R2578.strict)

theorem row2579 : RowHistogram (V2K14MovingAffine20.part2[3]) := by
  let r := V2K14MovingAffine20.part2[3]
  let s := (LargeSpectra.data290.complete LargeSpectra.valid290 LargeSpectra.unique290)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2579.groups R2579.strict
  · rw [show r.sourceIndex = 2623 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2579.tape R2579.word (canonical_masks LargeSpectra.data290 LargeSpectra.valid290 LargeSpectra.unique290 LargeSpectra.Tape290.bits LargeSpectra.Tape290.valid) R2579.groups
      R2579.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2579.weights by decide +kernel]
        exact R2579.endpoints_ok) (sorted_of_strict _ R2579.strict)

theorem row2580 : RowHistogram (V2K14MovingAffine20.part2[4]) := by
  let r := V2K14MovingAffine20.part2[4]
  let s := (LargeSpectra.data130.complete LargeSpectra.valid130 LargeSpectra.unique130)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2580.groups R2580.strict
  · rw [show r.sourceIndex = 2624 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2580.tape R2580.word (canonical_masks LargeSpectra.data130 LargeSpectra.valid130 LargeSpectra.unique130 LargeSpectra.Tape130.bits LargeSpectra.Tape130.valid) R2580.groups
      R2580.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2580.weights by decide +kernel]
        exact R2580.endpoints_ok) (sorted_of_strict _ R2580.strict)

theorem row2581 : RowHistogram (V2K14MovingAffine20.part2[5]) := by
  let r := V2K14MovingAffine20.part2[5]
  let s := (LargeSpectra.data279.complete LargeSpectra.valid279 LargeSpectra.unique279)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2581.groups R2581.strict
  · rw [show r.sourceIndex = 2625 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2581.tape R2581.word (canonical_masks LargeSpectra.data279 LargeSpectra.valid279 LargeSpectra.unique279 LargeSpectra.Tape279.bits LargeSpectra.Tape279.valid) R2581.groups
      R2581.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2581.weights by decide +kernel]
        exact R2581.endpoints_ok) (sorted_of_strict _ R2581.strict)

theorem row2582 : RowHistogram (V2K14MovingAffine20.part2[6]) := by
  let r := V2K14MovingAffine20.part2[6]
  let s := (LargeSpectra.data289.complete LargeSpectra.valid289 LargeSpectra.unique289)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2582.groups R2582.strict
  · rw [show r.sourceIndex = 2626 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2582.tape R2582.word (canonical_masks LargeSpectra.data289 LargeSpectra.valid289 LargeSpectra.unique289 LargeSpectra.Tape289.bits LargeSpectra.Tape289.valid) R2582.groups
      R2582.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2582.weights by decide +kernel]
        exact R2582.endpoints_ok) (sorted_of_strict _ R2582.strict)

theorem row2583 : RowHistogram (V2K14MovingAffine20.part2[7]) := by
  let r := V2K14MovingAffine20.part2[7]
  let s := (LargeSpectra.data289.complete LargeSpectra.valid289 LargeSpectra.unique289)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2583.groups R2583.strict
  · rw [show r.sourceIndex = 2627 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2583.tape R2583.word (canonical_masks LargeSpectra.data289 LargeSpectra.valid289 LargeSpectra.unique289 LargeSpectra.Tape289.bits LargeSpectra.Tape289.valid) R2583.groups
      R2583.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2583.weights by decide +kernel]
        exact R2583.endpoints_ok) (sorted_of_strict _ R2583.strict)

theorem V2K14GroupRows322_covered : ∀ r ∈ V2K14MovingAffine20.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2576
  · exact row2577
  · exact row2578
  · exact row2579
  · exact row2580
  · exact row2581
  · exact row2582
  · exact row2583

end DistinctCycleLengths.V2K14Moving.GroupChecks
