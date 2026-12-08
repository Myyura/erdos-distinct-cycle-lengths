module
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2496
public import DistinctCycleLengths.V2K14LargeTape270
public import DistinctCycleLengths.V2K14GroupEvidence2497
public import DistinctCycleLengths.V2K14LargeTape248
public import DistinctCycleLengths.V2K14GroupEvidence2498
public import DistinctCycleLengths.V2K14LargeTape143
public import DistinctCycleLengths.V2K14GroupEvidence2499
public import DistinctCycleLengths.V2K14LargeTape179
public import DistinctCycleLengths.V2K14GroupEvidence2500
public import DistinctCycleLengths.V2K14GroupEvidence2501
public import DistinctCycleLengths.V2K14GroupEvidence2502
public import DistinctCycleLengths.V2K14LargeTape206
public import DistinctCycleLengths.V2K14GroupEvidence2503

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2496 : RowHistogram (V2K14MovingAffine19.part8[0]) := by
  let r := V2K14MovingAffine19.part8[0]
  let s := (LargeSpectra.data270.complete LargeSpectra.valid270 LargeSpectra.unique270)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2496.groups R2496.strict
  · rw [show r.sourceIndex = 2540 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2496.tape R2496.word (canonical_masks LargeSpectra.data270 LargeSpectra.valid270 LargeSpectra.unique270 LargeSpectra.Tape270.bits LargeSpectra.Tape270.valid) R2496.groups
      R2496.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2496.weights by decide +kernel]
        exact R2496.endpoints_ok) (sorted_of_strict _ R2496.strict)

theorem row2497 : RowHistogram (V2K14MovingAffine19.part8[1]) := by
  let r := V2K14MovingAffine19.part8[1]
  let s := (LargeSpectra.data248.complete LargeSpectra.valid248 LargeSpectra.unique248)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2497.groups R2497.strict
  · rw [show r.sourceIndex = 2541 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2497.tape R2497.word (canonical_masks LargeSpectra.data248 LargeSpectra.valid248 LargeSpectra.unique248 LargeSpectra.Tape248.bits LargeSpectra.Tape248.valid) R2497.groups
      R2497.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2497.weights by decide +kernel]
        exact R2497.endpoints_ok) (sorted_of_strict _ R2497.strict)

theorem row2498 : RowHistogram (V2K14MovingAffine19.part8[2]) := by
  let r := V2K14MovingAffine19.part8[2]
  let s := (LargeSpectra.data143.complete LargeSpectra.valid143 LargeSpectra.unique143)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2498.groups R2498.strict
  · rw [show r.sourceIndex = 2542 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2498.tape R2498.word (canonical_masks LargeSpectra.data143 LargeSpectra.valid143 LargeSpectra.unique143 LargeSpectra.Tape143.bits LargeSpectra.Tape143.valid) R2498.groups
      R2498.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2498.weights by decide +kernel]
        exact R2498.endpoints_ok) (sorted_of_strict _ R2498.strict)

theorem row2499 : RowHistogram (V2K14MovingAffine19.part8[3]) := by
  let r := V2K14MovingAffine19.part8[3]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2499.groups R2499.strict
  · rw [show r.sourceIndex = 2543 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2499.tape R2499.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2499.groups
      R2499.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2499.weights by decide +kernel]
        exact R2499.endpoints_ok) (sorted_of_strict _ R2499.strict)

theorem row2500 : RowHistogram (V2K14MovingAffine19.part8[4]) := by
  let r := V2K14MovingAffine19.part8[4]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2500.groups R2500.strict
  · rw [show r.sourceIndex = 2544 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2500.tape R2500.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2500.groups
      R2500.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2500.weights by decide +kernel]
        exact R2500.endpoints_ok) (sorted_of_strict _ R2500.strict)

theorem row2501 : RowHistogram (V2K14MovingAffine19.part8[5]) := by
  let r := V2K14MovingAffine19.part8[5]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2501.groups R2501.strict
  · rw [show r.sourceIndex = 2545 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2501.tape R2501.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2501.groups
      R2501.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2501.weights by decide +kernel]
        exact R2501.endpoints_ok) (sorted_of_strict _ R2501.strict)

theorem row2502 : RowHistogram (V2K14MovingAffine19.part8[6]) := by
  let r := V2K14MovingAffine19.part8[6]
  let s := (LargeSpectra.data206.complete LargeSpectra.valid206 LargeSpectra.unique206)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2502.groups R2502.strict
  · rw [show r.sourceIndex = 2546 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2502.tape R2502.word (canonical_masks LargeSpectra.data206 LargeSpectra.valid206 LargeSpectra.unique206 LargeSpectra.Tape206.bits LargeSpectra.Tape206.valid) R2502.groups
      R2502.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2502.weights by decide +kernel]
        exact R2502.endpoints_ok) (sorted_of_strict _ R2502.strict)

theorem row2503 : RowHistogram (V2K14MovingAffine19.part8[7]) := by
  let r := V2K14MovingAffine19.part8[7]
  let s := (LargeSpectra.data206.complete LargeSpectra.valid206 LargeSpectra.unique206)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2503.groups R2503.strict
  · rw [show r.sourceIndex = 2547 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2503.tape R2503.word (canonical_masks LargeSpectra.data206 LargeSpectra.valid206 LargeSpectra.unique206 LargeSpectra.Tape206.bits LargeSpectra.Tape206.valid) R2503.groups
      R2503.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2503.weights by decide +kernel]
        exact R2503.endpoints_ok) (sorted_of_strict _ R2503.strict)

theorem V2K14GroupRows312_covered : ∀ r ∈ V2K14MovingAffine19.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2496
  · exact row2497
  · exact row2498
  · exact row2499
  · exact row2500
  · exact row2501
  · exact row2502
  · exact row2503

end DistinctCycleLengths.V2K14Moving.GroupChecks
