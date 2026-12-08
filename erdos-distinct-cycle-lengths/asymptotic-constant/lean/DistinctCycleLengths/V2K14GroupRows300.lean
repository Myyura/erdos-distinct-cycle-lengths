module
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2400
public import DistinctCycleLengths.V2K14MidShape122
public import DistinctCycleLengths.V2K14GroupEvidence2401
public import DistinctCycleLengths.V2K14MidShape128
public import DistinctCycleLengths.V2K14GroupEvidence2402
public import DistinctCycleLengths.V2K14MidShape030
public import DistinctCycleLengths.V2K14GroupEvidence2403
public import DistinctCycleLengths.V2K14LargeTape040
public import DistinctCycleLengths.V2K14GroupEvidence2404
public import DistinctCycleLengths.V2K14LargeTape196
public import DistinctCycleLengths.V2K14GroupEvidence2405
public import DistinctCycleLengths.V2K14MidShape058
public import DistinctCycleLengths.V2K14GroupEvidence2406
public import DistinctCycleLengths.V2K14LargeTape257
public import DistinctCycleLengths.V2K14GroupEvidence2407
public import DistinctCycleLengths.V2K14LargeTape057

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2400 : RowHistogram (V2K14MovingAffine18.part12[0]) := by
  let r := V2K14MovingAffine18.part12[0]
  let s := MidSpectra.shape122
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2400.groups R2400.strict
  · rw [show r.sourceIndex = 2444 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 192 R2400.tape R2400.word (explicit_masks _) R2400.groups
      R2400.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2400.weights by decide +kernel]
        exact R2400.endpoints_ok) (sorted_of_strict _ R2400.strict)

theorem row2401 : RowHistogram (V2K14MovingAffine18.part12[1]) := by
  let r := V2K14MovingAffine18.part12[1]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2401.groups R2401.strict
  · rw [show r.sourceIndex = 2445 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2401.tape R2401.word (explicit_masks _) R2401.groups
      R2401.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2401.weights by decide +kernel]
        exact R2401.endpoints_ok) (sorted_of_strict _ R2401.strict)

theorem row2402 : RowHistogram (V2K14MovingAffine18.part12[2]) := by
  let r := V2K14MovingAffine18.part12[2]
  let s := MidSpectra.shape30
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2402.groups R2402.strict
  · rw [show r.sourceIndex = 2446 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 209 R2402.tape R2402.word (explicit_masks _) R2402.groups
      R2402.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2402.weights by decide +kernel]
        exact R2402.endpoints_ok) (sorted_of_strict _ R2402.strict)

theorem row2403 : RowHistogram (V2K14MovingAffine18.part12[3]) := by
  let r := V2K14MovingAffine18.part12[3]
  let s := (LargeSpectra.data40.complete LargeSpectra.valid40 LargeSpectra.unique40)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2403.groups R2403.strict
  · rw [show r.sourceIndex = 2447 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2403.tape R2403.word (canonical_masks LargeSpectra.data40 LargeSpectra.valid40 LargeSpectra.unique40 LargeSpectra.Tape040.bits LargeSpectra.Tape040.valid) R2403.groups
      R2403.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2403.weights by decide +kernel]
        exact R2403.endpoints_ok) (sorted_of_strict _ R2403.strict)

theorem row2404 : RowHistogram (V2K14MovingAffine18.part12[4]) := by
  let r := V2K14MovingAffine18.part12[4]
  let s := (LargeSpectra.data196.complete LargeSpectra.valid196 LargeSpectra.unique196)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2404.groups R2404.strict
  · rw [show r.sourceIndex = 2448 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2404.tape R2404.word (canonical_masks LargeSpectra.data196 LargeSpectra.valid196 LargeSpectra.unique196 LargeSpectra.Tape196.bits LargeSpectra.Tape196.valid) R2404.groups
      R2404.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2404.weights by decide +kernel]
        exact R2404.endpoints_ok) (sorted_of_strict _ R2404.strict)

theorem row2405 : RowHistogram (V2K14MovingAffine18.part12[5]) := by
  let r := V2K14MovingAffine18.part12[5]
  let s := MidSpectra.shape58
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2405.groups R2405.strict
  · rw [show r.sourceIndex = 2449 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2405.tape R2405.word (explicit_masks _) R2405.groups
      R2405.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2405.weights by decide +kernel]
        exact R2405.endpoints_ok) (sorted_of_strict _ R2405.strict)

theorem row2406 : RowHistogram (V2K14MovingAffine18.part12[6]) := by
  let r := V2K14MovingAffine18.part12[6]
  let s := (LargeSpectra.data257.complete LargeSpectra.valid257 LargeSpectra.unique257)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2406.groups R2406.strict
  · rw [show r.sourceIndex = 2450 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2406.tape R2406.word (canonical_masks LargeSpectra.data257 LargeSpectra.valid257 LargeSpectra.unique257 LargeSpectra.Tape257.bits LargeSpectra.Tape257.valid) R2406.groups
      R2406.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2406.weights by decide +kernel]
        exact R2406.endpoints_ok) (sorted_of_strict _ R2406.strict)

theorem row2407 : RowHistogram (V2K14MovingAffine18.part12[7]) := by
  let r := V2K14MovingAffine18.part12[7]
  let s := (LargeSpectra.data57.complete LargeSpectra.valid57 LargeSpectra.unique57)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2407.groups R2407.strict
  · rw [show r.sourceIndex = 2451 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2407.tape R2407.word (canonical_masks LargeSpectra.data57 LargeSpectra.valid57 LargeSpectra.unique57 LargeSpectra.Tape057.bits LargeSpectra.Tape057.valid) R2407.groups
      R2407.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2407.weights by decide +kernel]
        exact R2407.endpoints_ok) (sorted_of_strict _ R2407.strict)

theorem V2K14GroupRows300_covered : ∀ r ∈ V2K14MovingAffine18.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2400
  · exact row2401
  · exact row2402
  · exact row2403
  · exact row2404
  · exact row2405
  · exact row2406
  · exact row2407

end DistinctCycleLengths.V2K14Moving.GroupChecks
