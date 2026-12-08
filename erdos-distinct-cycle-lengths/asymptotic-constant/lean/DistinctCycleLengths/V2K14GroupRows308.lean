module
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2464
public import DistinctCycleLengths.V2K14LargeTape022
public import DistinctCycleLengths.V2K14GroupEvidence2465
public import DistinctCycleLengths.V2K14MidShape039
public import DistinctCycleLengths.V2K14GroupEvidence2466
public import DistinctCycleLengths.V2K14GroupEvidence2467
public import DistinctCycleLengths.V2K14GroupEvidence2468
public import DistinctCycleLengths.V2K14GroupEvidence2469
public import DistinctCycleLengths.V2K14MidShape105
public import DistinctCycleLengths.V2K14GroupEvidence2470
public import DistinctCycleLengths.V2K14GroupEvidence2471

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2464 : RowHistogram (V2K14MovingAffine19.part4[0]) := by
  let r := V2K14MovingAffine19.part4[0]
  let s := (LargeSpectra.data22.complete LargeSpectra.valid22 LargeSpectra.unique22)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2464.groups R2464.strict
  · rw [show r.sourceIndex = 2508 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2464.tape R2464.word (canonical_masks LargeSpectra.data22 LargeSpectra.valid22 LargeSpectra.unique22 LargeSpectra.Tape022.bits LargeSpectra.Tape022.valid) R2464.groups
      R2464.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2464.weights by decide +kernel]
        exact R2464.endpoints_ok) (sorted_of_strict _ R2464.strict)

theorem row2465 : RowHistogram (V2K14MovingAffine19.part4[1]) := by
  let r := V2K14MovingAffine19.part4[1]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2465.groups R2465.strict
  · rw [show r.sourceIndex = 2509 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2465.tape R2465.word (explicit_masks _) R2465.groups
      R2465.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2465.weights by decide +kernel]
        exact R2465.endpoints_ok) (sorted_of_strict _ R2465.strict)

theorem row2466 : RowHistogram (V2K14MovingAffine19.part4[2]) := by
  let r := V2K14MovingAffine19.part4[2]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2466.groups R2466.strict
  · rw [show r.sourceIndex = 2510 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2466.tape R2466.word (explicit_masks _) R2466.groups
      R2466.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2466.weights by decide +kernel]
        exact R2466.endpoints_ok) (sorted_of_strict _ R2466.strict)

theorem row2467 : RowHistogram (V2K14MovingAffine19.part4[3]) := by
  let r := V2K14MovingAffine19.part4[3]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2467.groups R2467.strict
  · rw [show r.sourceIndex = 2511 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2467.tape R2467.word (explicit_masks _) R2467.groups
      R2467.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2467.weights by decide +kernel]
        exact R2467.endpoints_ok) (sorted_of_strict _ R2467.strict)

theorem row2468 : RowHistogram (V2K14MovingAffine19.part4[4]) := by
  let r := V2K14MovingAffine19.part4[4]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2468.groups R2468.strict
  · rw [show r.sourceIndex = 2512 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2468.tape R2468.word (explicit_masks _) R2468.groups
      R2468.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2468.weights by decide +kernel]
        exact R2468.endpoints_ok) (sorted_of_strict _ R2468.strict)

theorem row2469 : RowHistogram (V2K14MovingAffine19.part4[5]) := by
  let r := V2K14MovingAffine19.part4[5]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2469.groups R2469.strict
  · rw [show r.sourceIndex = 2513 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2469.tape R2469.word (explicit_masks _) R2469.groups
      R2469.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2469.weights by decide +kernel]
        exact R2469.endpoints_ok) (sorted_of_strict _ R2469.strict)

theorem row2470 : RowHistogram (V2K14MovingAffine19.part4[6]) := by
  let r := V2K14MovingAffine19.part4[6]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2470.groups R2470.strict
  · rw [show r.sourceIndex = 2514 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2470.tape R2470.word (explicit_masks _) R2470.groups
      R2470.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2470.weights by decide +kernel]
        exact R2470.endpoints_ok) (sorted_of_strict _ R2470.strict)

theorem row2471 : RowHistogram (V2K14MovingAffine19.part4[7]) := by
  let r := V2K14MovingAffine19.part4[7]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2471.groups R2471.strict
  · rw [show r.sourceIndex = 2515 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2471.tape R2471.word (explicit_masks _) R2471.groups
      R2471.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2471.weights by decide +kernel]
        exact R2471.endpoints_ok) (sorted_of_strict _ R2471.strict)

theorem V2K14GroupRows308_covered : ∀ r ∈ V2K14MovingAffine19.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2464
  · exact row2465
  · exact row2466
  · exact row2467
  · exact row2468
  · exact row2469
  · exact row2470
  · exact row2471

end DistinctCycleLengths.V2K14Moving.GroupChecks
