module
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2472
public import DistinctCycleLengths.V2K14MidShape041
public import DistinctCycleLengths.V2K14GroupEvidence2473
public import DistinctCycleLengths.V2K14MidShape010
public import DistinctCycleLengths.V2K14GroupEvidence2474
public import DistinctCycleLengths.V2K14MidShape105
public import DistinctCycleLengths.V2K14GroupEvidence2475
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14GroupEvidence2476
public import DistinctCycleLengths.V2K14MidShape039
public import DistinctCycleLengths.V2K14GroupEvidence2477
public import DistinctCycleLengths.V2K14GroupEvidence2478
public import DistinctCycleLengths.V2K14MidShape021
public import DistinctCycleLengths.V2K14GroupEvidence2479

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2472 : RowHistogram (V2K14MovingAffine19.part5[0]) := by
  let r := V2K14MovingAffine19.part5[0]
  let s := MidSpectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2472.groups R2472.strict
  · rw [show r.sourceIndex = 2516 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2472.tape R2472.word (explicit_masks _) R2472.groups
      R2472.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2472.weights by decide +kernel]
        exact R2472.endpoints_ok) (sorted_of_strict _ R2472.strict)

theorem row2473 : RowHistogram (V2K14MovingAffine19.part5[1]) := by
  let r := V2K14MovingAffine19.part5[1]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2473.groups R2473.strict
  · rw [show r.sourceIndex = 2517 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2473.tape R2473.word (explicit_masks _) R2473.groups
      R2473.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2473.weights by decide +kernel]
        exact R2473.endpoints_ok) (sorted_of_strict _ R2473.strict)

theorem row2474 : RowHistogram (V2K14MovingAffine19.part5[2]) := by
  let r := V2K14MovingAffine19.part5[2]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2474.groups R2474.strict
  · rw [show r.sourceIndex = 2518 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2474.tape R2474.word (explicit_masks _) R2474.groups
      R2474.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2474.weights by decide +kernel]
        exact R2474.endpoints_ok) (sorted_of_strict _ R2474.strict)

theorem row2475 : RowHistogram (V2K14MovingAffine19.part5[3]) := by
  let r := V2K14MovingAffine19.part5[3]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2475.groups R2475.strict
  · rw [show r.sourceIndex = 2519 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R2475.tape R2475.word (explicit_masks _) R2475.groups
      R2475.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2475.weights by decide +kernel]
        exact R2475.endpoints_ok) (sorted_of_strict _ R2475.strict)

theorem row2476 : RowHistogram (V2K14MovingAffine19.part5[4]) := by
  let r := V2K14MovingAffine19.part5[4]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2476.groups R2476.strict
  · rw [show r.sourceIndex = 2520 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2476.tape R2476.word (explicit_masks _) R2476.groups
      R2476.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2476.weights by decide +kernel]
        exact R2476.endpoints_ok) (sorted_of_strict _ R2476.strict)

theorem row2477 : RowHistogram (V2K14MovingAffine19.part5[5]) := by
  let r := V2K14MovingAffine19.part5[5]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2477.groups R2477.strict
  · rw [show r.sourceIndex = 2521 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2477.tape R2477.word (explicit_masks _) R2477.groups
      R2477.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2477.weights by decide +kernel]
        exact R2477.endpoints_ok) (sorted_of_strict _ R2477.strict)

theorem row2478 : RowHistogram (V2K14MovingAffine19.part5[6]) := by
  let r := V2K14MovingAffine19.part5[6]
  let s := MidSpectra.shape21
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2478.groups R2478.strict
  · rw [show r.sourceIndex = 2522 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2478.tape R2478.word (explicit_masks _) R2478.groups
      R2478.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2478.weights by decide +kernel]
        exact R2478.endpoints_ok) (sorted_of_strict _ R2478.strict)

theorem row2479 : RowHistogram (V2K14MovingAffine19.part5[7]) := by
  let r := V2K14MovingAffine19.part5[7]
  let s := MidSpectra.shape21
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2479.groups R2479.strict
  · rw [show r.sourceIndex = 2523 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2479.tape R2479.word (explicit_masks _) R2479.groups
      R2479.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2479.weights by decide +kernel]
        exact R2479.endpoints_ok) (sorted_of_strict _ R2479.strict)

theorem V2K14GroupRows309_covered : ∀ r ∈ V2K14MovingAffine19.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2472
  · exact row2473
  · exact row2474
  · exact row2475
  · exact row2476
  · exact row2477
  · exact row2478
  · exact row2479

end DistinctCycleLengths.V2K14Moving.GroupChecks
