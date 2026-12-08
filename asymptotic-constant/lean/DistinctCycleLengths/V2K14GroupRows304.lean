module
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2432
public import DistinctCycleLengths.V2K14MidShape128
public import DistinctCycleLengths.V2K14GroupEvidence2433
public import DistinctCycleLengths.V2K14LargeTape289
public import DistinctCycleLengths.V2K14GroupEvidence2434
public import DistinctCycleLengths.V2K14GroupEvidence2435
public import DistinctCycleLengths.V2K14MidShape136
public import DistinctCycleLengths.V2K14GroupEvidence2436
public import DistinctCycleLengths.V2K14LargeTape099
public import DistinctCycleLengths.V2K14GroupEvidence2437
public import DistinctCycleLengths.V2K14LargeTape318
public import DistinctCycleLengths.V2K14GroupEvidence2438
public import DistinctCycleLengths.V2K14GroupEvidence2439
public import DistinctCycleLengths.V2K14LargeTape247

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2432 : RowHistogram (V2K14MovingAffine19.part0[0]) := by
  let r := V2K14MovingAffine19.part0[0]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2432.groups R2432.strict
  · rw [show r.sourceIndex = 2476 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2432.tape R2432.word (explicit_masks _) R2432.groups
      R2432.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2432.weights by decide +kernel]
        exact R2432.endpoints_ok) (sorted_of_strict _ R2432.strict)

theorem row2433 : RowHistogram (V2K14MovingAffine19.part0[1]) := by
  let r := V2K14MovingAffine19.part0[1]
  let s := (LargeSpectra.data289.complete LargeSpectra.valid289 LargeSpectra.unique289)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2433.groups R2433.strict
  · rw [show r.sourceIndex = 2477 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2433.tape R2433.word (canonical_masks LargeSpectra.data289 LargeSpectra.valid289 LargeSpectra.unique289 LargeSpectra.Tape289.bits LargeSpectra.Tape289.valid) R2433.groups
      R2433.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2433.weights by decide +kernel]
        exact R2433.endpoints_ok) (sorted_of_strict _ R2433.strict)

theorem row2434 : RowHistogram (V2K14MovingAffine19.part0[2]) := by
  let r := V2K14MovingAffine19.part0[2]
  let s := (LargeSpectra.data289.complete LargeSpectra.valid289 LargeSpectra.unique289)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2434.groups R2434.strict
  · rw [show r.sourceIndex = 2478 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2434.tape R2434.word (canonical_masks LargeSpectra.data289 LargeSpectra.valid289 LargeSpectra.unique289 LargeSpectra.Tape289.bits LargeSpectra.Tape289.valid) R2434.groups
      R2434.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2434.weights by decide +kernel]
        exact R2434.endpoints_ok) (sorted_of_strict _ R2434.strict)

theorem row2435 : RowHistogram (V2K14MovingAffine19.part0[3]) := by
  let r := V2K14MovingAffine19.part0[3]
  let s := MidSpectra.shape136
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2435.groups R2435.strict
  · rw [show r.sourceIndex = 2479 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2435.tape R2435.word (explicit_masks _) R2435.groups
      R2435.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2435.weights by decide +kernel]
        exact R2435.endpoints_ok) (sorted_of_strict _ R2435.strict)

theorem row2436 : RowHistogram (V2K14MovingAffine19.part0[4]) := by
  let r := V2K14MovingAffine19.part0[4]
  let s := (LargeSpectra.data99.complete LargeSpectra.valid99 LargeSpectra.unique99)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2436.groups R2436.strict
  · rw [show r.sourceIndex = 2480 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2436.tape R2436.word (canonical_masks LargeSpectra.data99 LargeSpectra.valid99 LargeSpectra.unique99 LargeSpectra.Tape099.bits LargeSpectra.Tape099.valid) R2436.groups
      R2436.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2436.weights by decide +kernel]
        exact R2436.endpoints_ok) (sorted_of_strict _ R2436.strict)

theorem row2437 : RowHistogram (V2K14MovingAffine19.part0[5]) := by
  let r := V2K14MovingAffine19.part0[5]
  let s := (LargeSpectra.data318.complete LargeSpectra.valid318 LargeSpectra.unique318)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2437.groups R2437.strict
  · rw [show r.sourceIndex = 2481 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2437.tape R2437.word (canonical_masks LargeSpectra.data318 LargeSpectra.valid318 LargeSpectra.unique318 LargeSpectra.Tape318.bits LargeSpectra.Tape318.valid) R2437.groups
      R2437.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2437.weights by decide +kernel]
        exact R2437.endpoints_ok) (sorted_of_strict _ R2437.strict)

theorem row2438 : RowHistogram (V2K14MovingAffine19.part0[6]) := by
  let r := V2K14MovingAffine19.part0[6]
  let s := (LargeSpectra.data318.complete LargeSpectra.valid318 LargeSpectra.unique318)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2438.groups R2438.strict
  · rw [show r.sourceIndex = 2482 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2438.tape R2438.word (canonical_masks LargeSpectra.data318 LargeSpectra.valid318 LargeSpectra.unique318 LargeSpectra.Tape318.bits LargeSpectra.Tape318.valid) R2438.groups
      R2438.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2438.weights by decide +kernel]
        exact R2438.endpoints_ok) (sorted_of_strict _ R2438.strict)

theorem row2439 : RowHistogram (V2K14MovingAffine19.part0[7]) := by
  let r := V2K14MovingAffine19.part0[7]
  let s := (LargeSpectra.data247.complete LargeSpectra.valid247 LargeSpectra.unique247)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2439.groups R2439.strict
  · rw [show r.sourceIndex = 2483 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2439.tape R2439.word (canonical_masks LargeSpectra.data247 LargeSpectra.valid247 LargeSpectra.unique247 LargeSpectra.Tape247.bits LargeSpectra.Tape247.valid) R2439.groups
      R2439.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2439.weights by decide +kernel]
        exact R2439.endpoints_ok) (sorted_of_strict _ R2439.strict)

theorem V2K14GroupRows304_covered : ∀ r ∈ V2K14MovingAffine19.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2432
  · exact row2433
  · exact row2434
  · exact row2435
  · exact row2436
  · exact row2437
  · exact row2438
  · exact row2439

end DistinctCycleLengths.V2K14Moving.GroupChecks
