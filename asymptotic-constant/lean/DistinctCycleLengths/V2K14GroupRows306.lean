module
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2448
public import DistinctCycleLengths.V2K14LargeTape207
public import DistinctCycleLengths.V2K14GroupEvidence2449
public import DistinctCycleLengths.V2K14LargeTape154
public import DistinctCycleLengths.V2K14GroupEvidence2450
public import DistinctCycleLengths.V2K14LargeTape160
public import DistinctCycleLengths.V2K14GroupEvidence2451
public import DistinctCycleLengths.V2K14GroupEvidence2452
public import DistinctCycleLengths.V2K14LargeTape137
public import DistinctCycleLengths.V2K14GroupEvidence2453
public import DistinctCycleLengths.V2K14LargeTape179
public import DistinctCycleLengths.V2K14GroupEvidence2454
public import DistinctCycleLengths.V2K14GroupEvidence2455
public import DistinctCycleLengths.V2K14MidShape002

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2448 : RowHistogram (V2K14MovingAffine19.part2[0]) := by
  let r := V2K14MovingAffine19.part2[0]
  let s := (LargeSpectra.data207.complete LargeSpectra.valid207 LargeSpectra.unique207)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2448.groups R2448.strict
  · rw [show r.sourceIndex = 2492 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2448.tape R2448.word (canonical_masks LargeSpectra.data207 LargeSpectra.valid207 LargeSpectra.unique207 LargeSpectra.Tape207.bits LargeSpectra.Tape207.valid) R2448.groups
      R2448.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2448.weights by decide +kernel]
        exact R2448.endpoints_ok) (sorted_of_strict _ R2448.strict)

theorem row2449 : RowHistogram (V2K14MovingAffine19.part2[1]) := by
  let r := V2K14MovingAffine19.part2[1]
  let s := (LargeSpectra.data154.complete LargeSpectra.valid154 LargeSpectra.unique154)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2449.groups R2449.strict
  · rw [show r.sourceIndex = 2493 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2449.tape R2449.word (canonical_masks LargeSpectra.data154 LargeSpectra.valid154 LargeSpectra.unique154 LargeSpectra.Tape154.bits LargeSpectra.Tape154.valid) R2449.groups
      R2449.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2449.weights by decide +kernel]
        exact R2449.endpoints_ok) (sorted_of_strict _ R2449.strict)

theorem row2450 : RowHistogram (V2K14MovingAffine19.part2[2]) := by
  let r := V2K14MovingAffine19.part2[2]
  let s := (LargeSpectra.data160.complete LargeSpectra.valid160 LargeSpectra.unique160)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2450.groups R2450.strict
  · rw [show r.sourceIndex = 2494 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2450.tape R2450.word (canonical_masks LargeSpectra.data160 LargeSpectra.valid160 LargeSpectra.unique160 LargeSpectra.Tape160.bits LargeSpectra.Tape160.valid) R2450.groups
      R2450.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2450.weights by decide +kernel]
        exact R2450.endpoints_ok) (sorted_of_strict _ R2450.strict)

theorem row2451 : RowHistogram (V2K14MovingAffine19.part2[3]) := by
  let r := V2K14MovingAffine19.part2[3]
  let s := (LargeSpectra.data160.complete LargeSpectra.valid160 LargeSpectra.unique160)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2451.groups R2451.strict
  · rw [show r.sourceIndex = 2495 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2451.tape R2451.word (canonical_masks LargeSpectra.data160 LargeSpectra.valid160 LargeSpectra.unique160 LargeSpectra.Tape160.bits LargeSpectra.Tape160.valid) R2451.groups
      R2451.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2451.weights by decide +kernel]
        exact R2451.endpoints_ok) (sorted_of_strict _ R2451.strict)

theorem row2452 : RowHistogram (V2K14MovingAffine19.part2[4]) := by
  let r := V2K14MovingAffine19.part2[4]
  let s := (LargeSpectra.data137.complete LargeSpectra.valid137 LargeSpectra.unique137)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2452.groups R2452.strict
  · rw [show r.sourceIndex = 2496 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2452.tape R2452.word (canonical_masks LargeSpectra.data137 LargeSpectra.valid137 LargeSpectra.unique137 LargeSpectra.Tape137.bits LargeSpectra.Tape137.valid) R2452.groups
      R2452.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2452.weights by decide +kernel]
        exact R2452.endpoints_ok) (sorted_of_strict _ R2452.strict)

theorem row2453 : RowHistogram (V2K14MovingAffine19.part2[5]) := by
  let r := V2K14MovingAffine19.part2[5]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2453.groups R2453.strict
  · rw [show r.sourceIndex = 2497 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2453.tape R2453.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2453.groups
      R2453.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2453.weights by decide +kernel]
        exact R2453.endpoints_ok) (sorted_of_strict _ R2453.strict)

theorem row2454 : RowHistogram (V2K14MovingAffine19.part2[6]) := by
  let r := V2K14MovingAffine19.part2[6]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2454.groups R2454.strict
  · rw [show r.sourceIndex = 2498 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2454.tape R2454.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2454.groups
      R2454.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2454.weights by decide +kernel]
        exact R2454.endpoints_ok) (sorted_of_strict _ R2454.strict)

theorem row2455 : RowHistogram (V2K14MovingAffine19.part2[7]) := by
  let r := V2K14MovingAffine19.part2[7]
  let s := MidSpectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2455.groups R2455.strict
  · rw [show r.sourceIndex = 2499 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2455.tape R2455.word (explicit_masks _) R2455.groups
      R2455.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2455.weights by decide +kernel]
        exact R2455.endpoints_ok) (sorted_of_strict _ R2455.strict)

theorem V2K14GroupRows306_covered : ∀ r ∈ V2K14MovingAffine19.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2448
  · exact row2449
  · exact row2450
  · exact row2451
  · exact row2452
  · exact row2453
  · exact row2454
  · exact row2455

end DistinctCycleLengths.V2K14Moving.GroupChecks
