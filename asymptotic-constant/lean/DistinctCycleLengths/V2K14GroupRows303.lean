module
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2424
public import DistinctCycleLengths.V2K14MidShape053
public import DistinctCycleLengths.V2K14GroupEvidence2425
public import DistinctCycleLengths.V2K14LargeTape240
public import DistinctCycleLengths.V2K14GroupEvidence2426
public import DistinctCycleLengths.V2K14MidShape068
public import DistinctCycleLengths.V2K14GroupEvidence2427
public import DistinctCycleLengths.V2K14MidShape046
public import DistinctCycleLengths.V2K14GroupEvidence2428
public import DistinctCycleLengths.V2K14MidShape128
public import DistinctCycleLengths.V2K14GroupEvidence2429
public import DistinctCycleLengths.V2K14LargeTape220
public import DistinctCycleLengths.V2K14GroupEvidence2430
public import DistinctCycleLengths.V2K14LargeTape189
public import DistinctCycleLengths.V2K14GroupEvidence2431
public import DistinctCycleLengths.V2K14LargeTape129

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2424 : RowHistogram (V2K14MovingAffine18.part15[0]) := by
  let r := V2K14MovingAffine18.part15[0]
  let s := MidSpectra.shape53
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2424.groups R2424.strict
  · rw [show r.sourceIndex = 2468 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2424.tape R2424.word (explicit_masks _) R2424.groups
      R2424.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2424.weights by decide +kernel]
        exact R2424.endpoints_ok) (sorted_of_strict _ R2424.strict)

theorem row2425 : RowHistogram (V2K14MovingAffine18.part15[1]) := by
  let r := V2K14MovingAffine18.part15[1]
  let s := (LargeSpectra.data240.complete LargeSpectra.valid240 LargeSpectra.unique240)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2425.groups R2425.strict
  · rw [show r.sourceIndex = 2469 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2425.tape R2425.word (canonical_masks LargeSpectra.data240 LargeSpectra.valid240 LargeSpectra.unique240 LargeSpectra.Tape240.bits LargeSpectra.Tape240.valid) R2425.groups
      R2425.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2425.weights by decide +kernel]
        exact R2425.endpoints_ok) (sorted_of_strict _ R2425.strict)

theorem row2426 : RowHistogram (V2K14MovingAffine18.part15[2]) := by
  let r := V2K14MovingAffine18.part15[2]
  let s := MidSpectra.shape68
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2426.groups R2426.strict
  · rw [show r.sourceIndex = 2470 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2426.tape R2426.word (explicit_masks _) R2426.groups
      R2426.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2426.weights by decide +kernel]
        exact R2426.endpoints_ok) (sorted_of_strict _ R2426.strict)

theorem row2427 : RowHistogram (V2K14MovingAffine18.part15[3]) := by
  let r := V2K14MovingAffine18.part15[3]
  let s := MidSpectra.shape46
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2427.groups R2427.strict
  · rw [show r.sourceIndex = 2471 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2427.tape R2427.word (explicit_masks _) R2427.groups
      R2427.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2427.weights by decide +kernel]
        exact R2427.endpoints_ok) (sorted_of_strict _ R2427.strict)

theorem row2428 : RowHistogram (V2K14MovingAffine18.part15[4]) := by
  let r := V2K14MovingAffine18.part15[4]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2428.groups R2428.strict
  · rw [show r.sourceIndex = 2472 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2428.tape R2428.word (explicit_masks _) R2428.groups
      R2428.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2428.weights by decide +kernel]
        exact R2428.endpoints_ok) (sorted_of_strict _ R2428.strict)

theorem row2429 : RowHistogram (V2K14MovingAffine18.part15[5]) := by
  let r := V2K14MovingAffine18.part15[5]
  let s := (LargeSpectra.data220.complete LargeSpectra.valid220 LargeSpectra.unique220)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2429.groups R2429.strict
  · rw [show r.sourceIndex = 2473 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2429.tape R2429.word (canonical_masks LargeSpectra.data220 LargeSpectra.valid220 LargeSpectra.unique220 LargeSpectra.Tape220.bits LargeSpectra.Tape220.valid) R2429.groups
      R2429.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2429.weights by decide +kernel]
        exact R2429.endpoints_ok) (sorted_of_strict _ R2429.strict)

theorem row2430 : RowHistogram (V2K14MovingAffine18.part15[6]) := by
  let r := V2K14MovingAffine18.part15[6]
  let s := (LargeSpectra.data189.complete LargeSpectra.valid189 LargeSpectra.unique189)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2430.groups R2430.strict
  · rw [show r.sourceIndex = 2474 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2430.tape R2430.word (canonical_masks LargeSpectra.data189 LargeSpectra.valid189 LargeSpectra.unique189 LargeSpectra.Tape189.bits LargeSpectra.Tape189.valid) R2430.groups
      R2430.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2430.weights by decide +kernel]
        exact R2430.endpoints_ok) (sorted_of_strict _ R2430.strict)

theorem row2431 : RowHistogram (V2K14MovingAffine18.part15[7]) := by
  let r := V2K14MovingAffine18.part15[7]
  let s := (LargeSpectra.data129.complete LargeSpectra.valid129 LargeSpectra.unique129)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2431.groups R2431.strict
  · rw [show r.sourceIndex = 2475 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2431.tape R2431.word (canonical_masks LargeSpectra.data129 LargeSpectra.valid129 LargeSpectra.unique129 LargeSpectra.Tape129.bits LargeSpectra.Tape129.valid) R2431.groups
      R2431.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2431.weights by decide +kernel]
        exact R2431.endpoints_ok) (sorted_of_strict _ R2431.strict)

theorem V2K14GroupRows303_covered : ∀ r ∈ V2K14MovingAffine18.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2424
  · exact row2425
  · exact row2426
  · exact row2427
  · exact row2428
  · exact row2429
  · exact row2430
  · exact row2431

end DistinctCycleLengths.V2K14Moving.GroupChecks
