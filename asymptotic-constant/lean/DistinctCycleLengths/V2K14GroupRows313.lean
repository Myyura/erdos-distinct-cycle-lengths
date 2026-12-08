module
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2504
public import DistinctCycleLengths.V2K14LargeTape179
public import DistinctCycleLengths.V2K14GroupEvidence2505
public import DistinctCycleLengths.V2K14GroupEvidence2506
public import DistinctCycleLengths.V2K14GroupEvidence2507
public import DistinctCycleLengths.V2K14MidShape009
public import DistinctCycleLengths.V2K14GroupEvidence2508
public import DistinctCycleLengths.V2K14MidShape105
public import DistinctCycleLengths.V2K14GroupEvidence2509
public import DistinctCycleLengths.V2K14MidShape014
public import DistinctCycleLengths.V2K14GroupEvidence2510
public import DistinctCycleLengths.V2K14MidShape062
public import DistinctCycleLengths.V2K14GroupEvidence2511

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2504 : RowHistogram (V2K14MovingAffine19.part9[0]) := by
  let r := V2K14MovingAffine19.part9[0]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2504.groups R2504.strict
  · rw [show r.sourceIndex = 2548 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2504.tape R2504.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2504.groups
      R2504.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2504.weights by decide +kernel]
        exact R2504.endpoints_ok) (sorted_of_strict _ R2504.strict)

theorem row2505 : RowHistogram (V2K14MovingAffine19.part9[1]) := by
  let r := V2K14MovingAffine19.part9[1]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2505.groups R2505.strict
  · rw [show r.sourceIndex = 2549 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2505.tape R2505.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2505.groups
      R2505.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2505.weights by decide +kernel]
        exact R2505.endpoints_ok) (sorted_of_strict _ R2505.strict)

theorem row2506 : RowHistogram (V2K14MovingAffine19.part9[2]) := by
  let r := V2K14MovingAffine19.part9[2]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2506.groups R2506.strict
  · rw [show r.sourceIndex = 2550 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2506.tape R2506.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2506.groups
      R2506.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2506.weights by decide +kernel]
        exact R2506.endpoints_ok) (sorted_of_strict _ R2506.strict)

theorem row2507 : RowHistogram (V2K14MovingAffine19.part9[3]) := by
  let r := V2K14MovingAffine19.part9[3]
  let s := MidSpectra.shape9
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2507.groups R2507.strict
  · rw [show r.sourceIndex = 2551 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2507.tape R2507.word (explicit_masks _) R2507.groups
      R2507.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2507.weights by decide +kernel]
        exact R2507.endpoints_ok) (sorted_of_strict _ R2507.strict)

theorem row2508 : RowHistogram (V2K14MovingAffine19.part9[4]) := by
  let r := V2K14MovingAffine19.part9[4]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2508.groups R2508.strict
  · rw [show r.sourceIndex = 2552 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2508.tape R2508.word (explicit_masks _) R2508.groups
      R2508.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2508.weights by decide +kernel]
        exact R2508.endpoints_ok) (sorted_of_strict _ R2508.strict)

theorem row2509 : RowHistogram (V2K14MovingAffine19.part9[5]) := by
  let r := V2K14MovingAffine19.part9[5]
  let s := MidSpectra.shape14
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2509.groups R2509.strict
  · rw [show r.sourceIndex = 2553 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2509.tape R2509.word (explicit_masks _) R2509.groups
      R2509.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2509.weights by decide +kernel]
        exact R2509.endpoints_ok) (sorted_of_strict _ R2509.strict)

theorem row2510 : RowHistogram (V2K14MovingAffine19.part9[6]) := by
  let r := V2K14MovingAffine19.part9[6]
  let s := MidSpectra.shape62
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2510.groups R2510.strict
  · rw [show r.sourceIndex = 2554 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2510.tape R2510.word (explicit_masks _) R2510.groups
      R2510.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2510.weights by decide +kernel]
        exact R2510.endpoints_ok) (sorted_of_strict _ R2510.strict)

theorem row2511 : RowHistogram (V2K14MovingAffine19.part9[7]) := by
  let r := V2K14MovingAffine19.part9[7]
  let s := MidSpectra.shape62
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2511.groups R2511.strict
  · rw [show r.sourceIndex = 2555 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2511.tape R2511.word (explicit_masks _) R2511.groups
      R2511.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2511.weights by decide +kernel]
        exact R2511.endpoints_ok) (sorted_of_strict _ R2511.strict)

theorem V2K14GroupRows313_covered : ∀ r ∈ V2K14MovingAffine19.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2504
  · exact row2505
  · exact row2506
  · exact row2507
  · exact row2508
  · exact row2509
  · exact row2510
  · exact row2511

end DistinctCycleLengths.V2K14Moving.GroupChecks
