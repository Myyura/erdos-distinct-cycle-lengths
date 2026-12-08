module
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2408
public import DistinctCycleLengths.V2K14LargeTape283
public import DistinctCycleLengths.V2K14GroupEvidence2409
public import DistinctCycleLengths.V2K14LargeTape230
public import DistinctCycleLengths.V2K14GroupEvidence2410
public import DistinctCycleLengths.V2K14MidShape137
public import DistinctCycleLengths.V2K14GroupEvidence2411
public import DistinctCycleLengths.V2K14LargeTape242
public import DistinctCycleLengths.V2K14GroupEvidence2412
public import DistinctCycleLengths.V2K14LargeTape099
public import DistinctCycleLengths.V2K14GroupEvidence2413
public import DistinctCycleLengths.V2K14MidShape128
public import DistinctCycleLengths.V2K14GroupEvidence2414
public import DistinctCycleLengths.V2K14LargeTape326
public import DistinctCycleLengths.V2K14GroupEvidence2415

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2408 : RowHistogram (V2K14MovingAffine18.part13[0]) := by
  let r := V2K14MovingAffine18.part13[0]
  let s := (LargeSpectra.data283.complete LargeSpectra.valid283 LargeSpectra.unique283)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2408.groups R2408.strict
  · rw [show r.sourceIndex = 2452 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2408.tape R2408.word (canonical_masks LargeSpectra.data283 LargeSpectra.valid283 LargeSpectra.unique283 LargeSpectra.Tape283.bits LargeSpectra.Tape283.valid) R2408.groups
      R2408.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2408.weights by decide +kernel]
        exact R2408.endpoints_ok) (sorted_of_strict _ R2408.strict)

theorem row2409 : RowHistogram (V2K14MovingAffine18.part13[1]) := by
  let r := V2K14MovingAffine18.part13[1]
  let s := (LargeSpectra.data230.complete LargeSpectra.valid230 LargeSpectra.unique230)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2409.groups R2409.strict
  · rw [show r.sourceIndex = 2453 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2409.tape R2409.word (canonical_masks LargeSpectra.data230 LargeSpectra.valid230 LargeSpectra.unique230 LargeSpectra.Tape230.bits LargeSpectra.Tape230.valid) R2409.groups
      R2409.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2409.weights by decide +kernel]
        exact R2409.endpoints_ok) (sorted_of_strict _ R2409.strict)

theorem row2410 : RowHistogram (V2K14MovingAffine18.part13[2]) := by
  let r := V2K14MovingAffine18.part13[2]
  let s := MidSpectra.shape137
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2410.groups R2410.strict
  · rw [show r.sourceIndex = 2454 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R2410.tape R2410.word (explicit_masks _) R2410.groups
      R2410.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2410.weights by decide +kernel]
        exact R2410.endpoints_ok) (sorted_of_strict _ R2410.strict)

theorem row2411 : RowHistogram (V2K14MovingAffine18.part13[3]) := by
  let r := V2K14MovingAffine18.part13[3]
  let s := (LargeSpectra.data242.complete LargeSpectra.valid242 LargeSpectra.unique242)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2411.groups R2411.strict
  · rw [show r.sourceIndex = 2455 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2411.tape R2411.word (canonical_masks LargeSpectra.data242 LargeSpectra.valid242 LargeSpectra.unique242 LargeSpectra.Tape242.bits LargeSpectra.Tape242.valid) R2411.groups
      R2411.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2411.weights by decide +kernel]
        exact R2411.endpoints_ok) (sorted_of_strict _ R2411.strict)

theorem row2412 : RowHistogram (V2K14MovingAffine18.part13[4]) := by
  let r := V2K14MovingAffine18.part13[4]
  let s := (LargeSpectra.data99.complete LargeSpectra.valid99 LargeSpectra.unique99)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2412.groups R2412.strict
  · rw [show r.sourceIndex = 2456 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2412.tape R2412.word (canonical_masks LargeSpectra.data99 LargeSpectra.valid99 LargeSpectra.unique99 LargeSpectra.Tape099.bits LargeSpectra.Tape099.valid) R2412.groups
      R2412.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2412.weights by decide +kernel]
        exact R2412.endpoints_ok) (sorted_of_strict _ R2412.strict)

theorem row2413 : RowHistogram (V2K14MovingAffine18.part13[5]) := by
  let r := V2K14MovingAffine18.part13[5]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2413.groups R2413.strict
  · rw [show r.sourceIndex = 2457 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2413.tape R2413.word (explicit_masks _) R2413.groups
      R2413.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2413.weights by decide +kernel]
        exact R2413.endpoints_ok) (sorted_of_strict _ R2413.strict)

theorem row2414 : RowHistogram (V2K14MovingAffine18.part13[6]) := by
  let r := V2K14MovingAffine18.part13[6]
  let s := (LargeSpectra.data326.complete LargeSpectra.valid326 LargeSpectra.unique326)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2414.groups R2414.strict
  · rw [show r.sourceIndex = 2458 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2414.tape R2414.word (canonical_masks LargeSpectra.data326 LargeSpectra.valid326 LargeSpectra.unique326 LargeSpectra.Tape326.bits LargeSpectra.Tape326.valid) R2414.groups
      R2414.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2414.weights by decide +kernel]
        exact R2414.endpoints_ok) (sorted_of_strict _ R2414.strict)

theorem row2415 : RowHistogram (V2K14MovingAffine18.part13[7]) := by
  let r := V2K14MovingAffine18.part13[7]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2415.groups R2415.strict
  · rw [show r.sourceIndex = 2459 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2415.tape R2415.word (explicit_masks _) R2415.groups
      R2415.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2415.weights by decide +kernel]
        exact R2415.endpoints_ok) (sorted_of_strict _ R2415.strict)

theorem V2K14GroupRows301_covered : ∀ r ∈ V2K14MovingAffine18.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2408
  · exact row2409
  · exact row2410
  · exact row2411
  · exact row2412
  · exact row2413
  · exact row2414
  · exact row2415

end DistinctCycleLengths.V2K14Moving.GroupChecks
