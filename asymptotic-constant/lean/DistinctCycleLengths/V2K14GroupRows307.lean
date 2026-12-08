module
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2456
public import DistinctCycleLengths.V2K14MidShape002
public import DistinctCycleLengths.V2K14GroupEvidence2457
public import DistinctCycleLengths.V2K14MidShape105
public import DistinctCycleLengths.V2K14GroupEvidence2458
public import DistinctCycleLengths.V2K14GroupEvidence2459
public import DistinctCycleLengths.V2K14MidShape039
public import DistinctCycleLengths.V2K14GroupEvidence2460
public import DistinctCycleLengths.V2K14MidShape010
public import DistinctCycleLengths.V2K14GroupEvidence2461
public import DistinctCycleLengths.V2K14GroupEvidence2462
public import DistinctCycleLengths.V2K14MidShape061
public import DistinctCycleLengths.V2K14GroupEvidence2463
public import DistinctCycleLengths.V2K14LargeTape022

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2456 : RowHistogram (V2K14MovingAffine19.part3[0]) := by
  let r := V2K14MovingAffine19.part3[0]
  let s := MidSpectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2456.groups R2456.strict
  · rw [show r.sourceIndex = 2500 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2456.tape R2456.word (explicit_masks _) R2456.groups
      R2456.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2456.weights by decide +kernel]
        exact R2456.endpoints_ok) (sorted_of_strict _ R2456.strict)

theorem row2457 : RowHistogram (V2K14MovingAffine19.part3[1]) := by
  let r := V2K14MovingAffine19.part3[1]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2457.groups R2457.strict
  · rw [show r.sourceIndex = 2501 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2457.tape R2457.word (explicit_masks _) R2457.groups
      R2457.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2457.weights by decide +kernel]
        exact R2457.endpoints_ok) (sorted_of_strict _ R2457.strict)

theorem row2458 : RowHistogram (V2K14MovingAffine19.part3[2]) := by
  let r := V2K14MovingAffine19.part3[2]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2458.groups R2458.strict
  · rw [show r.sourceIndex = 2502 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2458.tape R2458.word (explicit_masks _) R2458.groups
      R2458.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2458.weights by decide +kernel]
        exact R2458.endpoints_ok) (sorted_of_strict _ R2458.strict)

theorem row2459 : RowHistogram (V2K14MovingAffine19.part3[3]) := by
  let r := V2K14MovingAffine19.part3[3]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2459.groups R2459.strict
  · rw [show r.sourceIndex = 2503 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2459.tape R2459.word (explicit_masks _) R2459.groups
      R2459.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2459.weights by decide +kernel]
        exact R2459.endpoints_ok) (sorted_of_strict _ R2459.strict)

theorem row2460 : RowHistogram (V2K14MovingAffine19.part3[4]) := by
  let r := V2K14MovingAffine19.part3[4]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2460.groups R2460.strict
  · rw [show r.sourceIndex = 2504 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2460.tape R2460.word (explicit_masks _) R2460.groups
      R2460.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2460.weights by decide +kernel]
        exact R2460.endpoints_ok) (sorted_of_strict _ R2460.strict)

theorem row2461 : RowHistogram (V2K14MovingAffine19.part3[5]) := by
  let r := V2K14MovingAffine19.part3[5]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2461.groups R2461.strict
  · rw [show r.sourceIndex = 2505 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2461.tape R2461.word (explicit_masks _) R2461.groups
      R2461.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2461.weights by decide +kernel]
        exact R2461.endpoints_ok) (sorted_of_strict _ R2461.strict)

theorem row2462 : RowHistogram (V2K14MovingAffine19.part3[6]) := by
  let r := V2K14MovingAffine19.part3[6]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2462.groups R2462.strict
  · rw [show r.sourceIndex = 2506 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2462.tape R2462.word (explicit_masks _) R2462.groups
      R2462.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2462.weights by decide +kernel]
        exact R2462.endpoints_ok) (sorted_of_strict _ R2462.strict)

theorem row2463 : RowHistogram (V2K14MovingAffine19.part3[7]) := by
  let r := V2K14MovingAffine19.part3[7]
  let s := (LargeSpectra.data22.complete LargeSpectra.valid22 LargeSpectra.unique22)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2463.groups R2463.strict
  · rw [show r.sourceIndex = 2507 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2463.tape R2463.word (canonical_masks LargeSpectra.data22 LargeSpectra.valid22 LargeSpectra.unique22 LargeSpectra.Tape022.bits LargeSpectra.Tape022.valid) R2463.groups
      R2463.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2463.weights by decide +kernel]
        exact R2463.endpoints_ok) (sorted_of_strict _ R2463.strict)

theorem V2K14GroupRows307_covered : ∀ r ∈ V2K14MovingAffine19.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2456
  · exact row2457
  · exact row2458
  · exact row2459
  · exact row2460
  · exact row2461
  · exact row2462
  · exact row2463

end DistinctCycleLengths.V2K14Moving.GroupChecks
