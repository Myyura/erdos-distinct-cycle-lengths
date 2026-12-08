module
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2536
public import DistinctCycleLengths.V2K14LargeTape141
public import DistinctCycleLengths.V2K14GroupEvidence2537
public import DistinctCycleLengths.V2K14LargeTape160
public import DistinctCycleLengths.V2K14GroupEvidence2538
public import DistinctCycleLengths.V2K14MidShape033
public import DistinctCycleLengths.V2K14GroupEvidence2539
public import DistinctCycleLengths.V2K14LargeTape221
public import DistinctCycleLengths.V2K14GroupEvidence2540
public import DistinctCycleLengths.V2K14LargeTape172
public import DistinctCycleLengths.V2K14GroupEvidence2541
public import DistinctCycleLengths.V2K14LargeTape231
public import DistinctCycleLengths.V2K14GroupEvidence2542
public import DistinctCycleLengths.V2K14LargeTape245
public import DistinctCycleLengths.V2K14GroupEvidence2543
public import DistinctCycleLengths.V2K14LargeTape133

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2536 : RowHistogram (V2K14MovingAffine19.part13[0]) := by
  let r := V2K14MovingAffine19.part13[0]
  let s := (LargeSpectra.data141.complete LargeSpectra.valid141 LargeSpectra.unique141)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2536.groups R2536.strict
  · rw [show r.sourceIndex = 2580 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2536.tape R2536.word (canonical_masks LargeSpectra.data141 LargeSpectra.valid141 LargeSpectra.unique141 LargeSpectra.Tape141.bits LargeSpectra.Tape141.valid) R2536.groups
      R2536.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2536.weights by decide +kernel]
        exact R2536.endpoints_ok) (sorted_of_strict _ R2536.strict)

theorem row2537 : RowHistogram (V2K14MovingAffine19.part13[1]) := by
  let r := V2K14MovingAffine19.part13[1]
  let s := (LargeSpectra.data160.complete LargeSpectra.valid160 LargeSpectra.unique160)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2537.groups R2537.strict
  · rw [show r.sourceIndex = 2581 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2537.tape R2537.word (canonical_masks LargeSpectra.data160 LargeSpectra.valid160 LargeSpectra.unique160 LargeSpectra.Tape160.bits LargeSpectra.Tape160.valid) R2537.groups
      R2537.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2537.weights by decide +kernel]
        exact R2537.endpoints_ok) (sorted_of_strict _ R2537.strict)

theorem row2538 : RowHistogram (V2K14MovingAffine19.part13[2]) := by
  let r := V2K14MovingAffine19.part13[2]
  let s := MidSpectra.shape33
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2538.groups R2538.strict
  · rw [show r.sourceIndex = 2582 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R2538.tape R2538.word (explicit_masks _) R2538.groups
      R2538.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2538.weights by decide +kernel]
        exact R2538.endpoints_ok) (sorted_of_strict _ R2538.strict)

theorem row2539 : RowHistogram (V2K14MovingAffine19.part13[3]) := by
  let r := V2K14MovingAffine19.part13[3]
  let s := (LargeSpectra.data221.complete LargeSpectra.valid221 LargeSpectra.unique221)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2539.groups R2539.strict
  · rw [show r.sourceIndex = 2583 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2539.tape R2539.word (canonical_masks LargeSpectra.data221 LargeSpectra.valid221 LargeSpectra.unique221 LargeSpectra.Tape221.bits LargeSpectra.Tape221.valid) R2539.groups
      R2539.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2539.weights by decide +kernel]
        exact R2539.endpoints_ok) (sorted_of_strict _ R2539.strict)

theorem row2540 : RowHistogram (V2K14MovingAffine19.part13[4]) := by
  let r := V2K14MovingAffine19.part13[4]
  let s := (LargeSpectra.data172.complete LargeSpectra.valid172 LargeSpectra.unique172)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2540.groups R2540.strict
  · rw [show r.sourceIndex = 2584 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2540.tape R2540.word (canonical_masks LargeSpectra.data172 LargeSpectra.valid172 LargeSpectra.unique172 LargeSpectra.Tape172.bits LargeSpectra.Tape172.valid) R2540.groups
      R2540.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2540.weights by decide +kernel]
        exact R2540.endpoints_ok) (sorted_of_strict _ R2540.strict)

theorem row2541 : RowHistogram (V2K14MovingAffine19.part13[5]) := by
  let r := V2K14MovingAffine19.part13[5]
  let s := (LargeSpectra.data231.complete LargeSpectra.valid231 LargeSpectra.unique231)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2541.groups R2541.strict
  · rw [show r.sourceIndex = 2585 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2541.tape R2541.word (canonical_masks LargeSpectra.data231 LargeSpectra.valid231 LargeSpectra.unique231 LargeSpectra.Tape231.bits LargeSpectra.Tape231.valid) R2541.groups
      R2541.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2541.weights by decide +kernel]
        exact R2541.endpoints_ok) (sorted_of_strict _ R2541.strict)

theorem row2542 : RowHistogram (V2K14MovingAffine19.part13[6]) := by
  let r := V2K14MovingAffine19.part13[6]
  let s := (LargeSpectra.data245.complete LargeSpectra.valid245 LargeSpectra.unique245)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2542.groups R2542.strict
  · rw [show r.sourceIndex = 2586 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2542.tape R2542.word (canonical_masks LargeSpectra.data245 LargeSpectra.valid245 LargeSpectra.unique245 LargeSpectra.Tape245.bits LargeSpectra.Tape245.valid) R2542.groups
      R2542.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2542.weights by decide +kernel]
        exact R2542.endpoints_ok) (sorted_of_strict _ R2542.strict)

theorem row2543 : RowHistogram (V2K14MovingAffine19.part13[7]) := by
  let r := V2K14MovingAffine19.part13[7]
  let s := (LargeSpectra.data133.complete LargeSpectra.valid133 LargeSpectra.unique133)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2543.groups R2543.strict
  · rw [show r.sourceIndex = 2587 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2543.tape R2543.word (canonical_masks LargeSpectra.data133 LargeSpectra.valid133 LargeSpectra.unique133 LargeSpectra.Tape133.bits LargeSpectra.Tape133.valid) R2543.groups
      R2543.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2543.weights by decide +kernel]
        exact R2543.endpoints_ok) (sorted_of_strict _ R2543.strict)

theorem V2K14GroupRows317_covered : ∀ r ∈ V2K14MovingAffine19.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2536
  · exact row2537
  · exact row2538
  · exact row2539
  · exact row2540
  · exact row2541
  · exact row2542
  · exact row2543

end DistinctCycleLengths.V2K14Moving.GroupChecks
