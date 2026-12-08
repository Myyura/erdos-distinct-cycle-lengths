module
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2416
public import DistinctCycleLengths.V2K14LargeTape026
public import DistinctCycleLengths.V2K14GroupEvidence2417
public import DistinctCycleLengths.V2K14LargeTape046
public import DistinctCycleLengths.V2K14GroupEvidence2418
public import DistinctCycleLengths.V2K14LargeTape012
public import DistinctCycleLengths.V2K14GroupEvidence2419
public import DistinctCycleLengths.V2K14LargeTape049
public import DistinctCycleLengths.V2K14GroupEvidence2420
public import DistinctCycleLengths.V2K14LargeTape338
public import DistinctCycleLengths.V2K14GroupEvidence2421
public import DistinctCycleLengths.V2K14LargeTape199
public import DistinctCycleLengths.V2K14GroupEvidence2422
public import DistinctCycleLengths.V2K14LargeTape246
public import DistinctCycleLengths.V2K14GroupEvidence2423
public import DistinctCycleLengths.V2K14MidShape020

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2416 : RowHistogram (V2K14MovingAffine18.part14[0]) := by
  let r := V2K14MovingAffine18.part14[0]
  let s := (LargeSpectra.data26.complete LargeSpectra.valid26 LargeSpectra.unique26)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2416.groups R2416.strict
  · rw [show r.sourceIndex = 2460 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2416.tape R2416.word (canonical_masks LargeSpectra.data26 LargeSpectra.valid26 LargeSpectra.unique26 LargeSpectra.Tape026.bits LargeSpectra.Tape026.valid) R2416.groups
      R2416.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2416.weights by decide +kernel]
        exact R2416.endpoints_ok) (sorted_of_strict _ R2416.strict)

theorem row2417 : RowHistogram (V2K14MovingAffine18.part14[1]) := by
  let r := V2K14MovingAffine18.part14[1]
  let s := (LargeSpectra.data46.complete LargeSpectra.valid46 LargeSpectra.unique46)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2417.groups R2417.strict
  · rw [show r.sourceIndex = 2461 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2417.tape R2417.word (canonical_masks LargeSpectra.data46 LargeSpectra.valid46 LargeSpectra.unique46 LargeSpectra.Tape046.bits LargeSpectra.Tape046.valid) R2417.groups
      R2417.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2417.weights by decide +kernel]
        exact R2417.endpoints_ok) (sorted_of_strict _ R2417.strict)

theorem row2418 : RowHistogram (V2K14MovingAffine18.part14[2]) := by
  let r := V2K14MovingAffine18.part14[2]
  let s := (LargeSpectra.data12.complete LargeSpectra.valid12 LargeSpectra.unique12)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2418.groups R2418.strict
  · rw [show r.sourceIndex = 2462 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2418.tape R2418.word (canonical_masks LargeSpectra.data12 LargeSpectra.valid12 LargeSpectra.unique12 LargeSpectra.Tape012.bits LargeSpectra.Tape012.valid) R2418.groups
      R2418.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2418.weights by decide +kernel]
        exact R2418.endpoints_ok) (sorted_of_strict _ R2418.strict)

theorem row2419 : RowHistogram (V2K14MovingAffine18.part14[3]) := by
  let r := V2K14MovingAffine18.part14[3]
  let s := (LargeSpectra.data49.complete LargeSpectra.valid49 LargeSpectra.unique49)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2419.groups R2419.strict
  · rw [show r.sourceIndex = 2463 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2419.tape R2419.word (canonical_masks LargeSpectra.data49 LargeSpectra.valid49 LargeSpectra.unique49 LargeSpectra.Tape049.bits LargeSpectra.Tape049.valid) R2419.groups
      R2419.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2419.weights by decide +kernel]
        exact R2419.endpoints_ok) (sorted_of_strict _ R2419.strict)

theorem row2420 : RowHistogram (V2K14MovingAffine18.part14[4]) := by
  let r := V2K14MovingAffine18.part14[4]
  let s := (LargeSpectra.data338.complete LargeSpectra.valid338 LargeSpectra.unique338)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2420.groups R2420.strict
  · rw [show r.sourceIndex = 2464 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2420.tape R2420.word (canonical_masks LargeSpectra.data338 LargeSpectra.valid338 LargeSpectra.unique338 LargeSpectra.Tape338.bits LargeSpectra.Tape338.valid) R2420.groups
      R2420.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2420.weights by decide +kernel]
        exact R2420.endpoints_ok) (sorted_of_strict _ R2420.strict)

theorem row2421 : RowHistogram (V2K14MovingAffine18.part14[5]) := by
  let r := V2K14MovingAffine18.part14[5]
  let s := (LargeSpectra.data199.complete LargeSpectra.valid199 LargeSpectra.unique199)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2421.groups R2421.strict
  · rw [show r.sourceIndex = 2465 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2421.tape R2421.word (canonical_masks LargeSpectra.data199 LargeSpectra.valid199 LargeSpectra.unique199 LargeSpectra.Tape199.bits LargeSpectra.Tape199.valid) R2421.groups
      R2421.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2421.weights by decide +kernel]
        exact R2421.endpoints_ok) (sorted_of_strict _ R2421.strict)

theorem row2422 : RowHistogram (V2K14MovingAffine18.part14[6]) := by
  let r := V2K14MovingAffine18.part14[6]
  let s := (LargeSpectra.data246.complete LargeSpectra.valid246 LargeSpectra.unique246)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2422.groups R2422.strict
  · rw [show r.sourceIndex = 2466 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2422.tape R2422.word (canonical_masks LargeSpectra.data246 LargeSpectra.valid246 LargeSpectra.unique246 LargeSpectra.Tape246.bits LargeSpectra.Tape246.valid) R2422.groups
      R2422.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2422.weights by decide +kernel]
        exact R2422.endpoints_ok) (sorted_of_strict _ R2422.strict)

theorem row2423 : RowHistogram (V2K14MovingAffine18.part14[7]) := by
  let r := V2K14MovingAffine18.part14[7]
  let s := MidSpectra.shape20
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2423.groups R2423.strict
  · rw [show r.sourceIndex = 2467 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2423.tape R2423.word (explicit_masks _) R2423.groups
      R2423.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2423.weights by decide +kernel]
        exact R2423.endpoints_ok) (sorted_of_strict _ R2423.strict)

theorem V2K14GroupRows302_covered : ∀ r ∈ V2K14MovingAffine18.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2416
  · exact row2417
  · exact row2418
  · exact row2419
  · exact row2420
  · exact row2421
  · exact row2422
  · exact row2423

end DistinctCycleLengths.V2K14Moving.GroupChecks
