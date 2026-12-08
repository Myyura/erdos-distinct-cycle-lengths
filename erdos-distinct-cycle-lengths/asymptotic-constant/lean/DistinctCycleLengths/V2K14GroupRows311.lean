module
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2488
public import DistinctCycleLengths.V2K14LargeTape086
public import DistinctCycleLengths.V2K14GroupEvidence2489
public import DistinctCycleLengths.V2K14GroupEvidence2490
public import DistinctCycleLengths.V2K14LargeTape085
public import DistinctCycleLengths.V2K14GroupEvidence2491
public import DistinctCycleLengths.V2K14GroupEvidence2492
public import DistinctCycleLengths.V2K14LargeTape250
public import DistinctCycleLengths.V2K14GroupEvidence2493
public import DistinctCycleLengths.V2K14LargeTape290
public import DistinctCycleLengths.V2K14GroupEvidence2494
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence2495

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2488 : RowHistogram (V2K14MovingAffine19.part7[0]) := by
  let r := V2K14MovingAffine19.part7[0]
  let s := (LargeSpectra.data86.complete LargeSpectra.valid86 LargeSpectra.unique86)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2488.groups R2488.strict
  · rw [show r.sourceIndex = 2532 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2488.tape R2488.word (canonical_masks LargeSpectra.data86 LargeSpectra.valid86 LargeSpectra.unique86 LargeSpectra.Tape086.bits LargeSpectra.Tape086.valid) R2488.groups
      R2488.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2488.weights by decide +kernel]
        exact R2488.endpoints_ok) (sorted_of_strict _ R2488.strict)

theorem row2489 : RowHistogram (V2K14MovingAffine19.part7[1]) := by
  let r := V2K14MovingAffine19.part7[1]
  let s := (LargeSpectra.data86.complete LargeSpectra.valid86 LargeSpectra.unique86)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2489.groups R2489.strict
  · rw [show r.sourceIndex = 2533 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2489.tape R2489.word (canonical_masks LargeSpectra.data86 LargeSpectra.valid86 LargeSpectra.unique86 LargeSpectra.Tape086.bits LargeSpectra.Tape086.valid) R2489.groups
      R2489.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R2489.weights by decide +kernel]
        exact R2489.endpoints_ok) (sorted_of_strict _ R2489.strict)

theorem row2490 : RowHistogram (V2K14MovingAffine19.part7[2]) := by
  let r := V2K14MovingAffine19.part7[2]
  let s := (LargeSpectra.data85.complete LargeSpectra.valid85 LargeSpectra.unique85)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2490.groups R2490.strict
  · rw [show r.sourceIndex = 2534 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2490.tape R2490.word (canonical_masks LargeSpectra.data85 LargeSpectra.valid85 LargeSpectra.unique85 LargeSpectra.Tape085.bits LargeSpectra.Tape085.valid) R2490.groups
      R2490.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2490.weights by decide +kernel]
        exact R2490.endpoints_ok) (sorted_of_strict _ R2490.strict)

theorem row2491 : RowHistogram (V2K14MovingAffine19.part7[3]) := by
  let r := V2K14MovingAffine19.part7[3]
  let s := (LargeSpectra.data85.complete LargeSpectra.valid85 LargeSpectra.unique85)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2491.groups R2491.strict
  · rw [show r.sourceIndex = 2535 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2491.tape R2491.word (canonical_masks LargeSpectra.data85 LargeSpectra.valid85 LargeSpectra.unique85 LargeSpectra.Tape085.bits LargeSpectra.Tape085.valid) R2491.groups
      R2491.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2491.weights by decide +kernel]
        exact R2491.endpoints_ok) (sorted_of_strict _ R2491.strict)

theorem row2492 : RowHistogram (V2K14MovingAffine19.part7[4]) := by
  let r := V2K14MovingAffine19.part7[4]
  let s := (LargeSpectra.data250.complete LargeSpectra.valid250 LargeSpectra.unique250)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2492.groups R2492.strict
  · rw [show r.sourceIndex = 2536 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2492.tape R2492.word (canonical_masks LargeSpectra.data250 LargeSpectra.valid250 LargeSpectra.unique250 LargeSpectra.Tape250.bits LargeSpectra.Tape250.valid) R2492.groups
      R2492.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2492.weights by decide +kernel]
        exact R2492.endpoints_ok) (sorted_of_strict _ R2492.strict)

theorem row2493 : RowHistogram (V2K14MovingAffine19.part7[5]) := by
  let r := V2K14MovingAffine19.part7[5]
  let s := (LargeSpectra.data290.complete LargeSpectra.valid290 LargeSpectra.unique290)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2493.groups R2493.strict
  · rw [show r.sourceIndex = 2537 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2493.tape R2493.word (canonical_masks LargeSpectra.data290 LargeSpectra.valid290 LargeSpectra.unique290 LargeSpectra.Tape290.bits LargeSpectra.Tape290.valid) R2493.groups
      R2493.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2493.weights by decide +kernel]
        exact R2493.endpoints_ok) (sorted_of_strict _ R2493.strict)

theorem row2494 : RowHistogram (V2K14MovingAffine19.part7[6]) := by
  let r := V2K14MovingAffine19.part7[6]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2494.groups R2494.strict
  · rw [show r.sourceIndex = 2538 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2494.tape R2494.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2494.groups
      R2494.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2494.weights by decide +kernel]
        exact R2494.endpoints_ok) (sorted_of_strict _ R2494.strict)

theorem row2495 : RowHistogram (V2K14MovingAffine19.part7[7]) := by
  let r := V2K14MovingAffine19.part7[7]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2495.groups R2495.strict
  · rw [show r.sourceIndex = 2539 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2495.tape R2495.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2495.groups
      R2495.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2495.weights by decide +kernel]
        exact R2495.endpoints_ok) (sorted_of_strict _ R2495.strict)

theorem V2K14GroupRows311_covered : ∀ r ∈ V2K14MovingAffine19.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2488
  · exact row2489
  · exact row2490
  · exact row2491
  · exact row2492
  · exact row2493
  · exact row2494
  · exact row2495

end DistinctCycleLengths.V2K14Moving.GroupChecks
