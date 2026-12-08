module
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2344
public import DistinctCycleLengths.V2K14LargeTape122
public import DistinctCycleLengths.V2K14GroupEvidence2345
public import DistinctCycleLengths.V2K14LargeTape121
public import DistinctCycleLengths.V2K14GroupEvidence2346
public import DistinctCycleLengths.V2K14LargeTape275
public import DistinctCycleLengths.V2K14GroupEvidence2347
public import DistinctCycleLengths.V2K14MidShape036
public import DistinctCycleLengths.V2K14GroupEvidence2348
public import DistinctCycleLengths.V2K14MidShape103
public import DistinctCycleLengths.V2K14GroupEvidence2349
public import DistinctCycleLengths.V2K14LargeTape090
public import DistinctCycleLengths.V2K14GroupEvidence2350
public import DistinctCycleLengths.V2K14LargeTape074
public import DistinctCycleLengths.V2K14GroupEvidence2351
public import DistinctCycleLengths.V2K14MidShape007

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2344 : RowHistogram (V2K14MovingAffine18.part5[0]) := by
  let r := V2K14MovingAffine18.part5[0]
  let s := (LargeSpectra.data122.complete LargeSpectra.valid122 LargeSpectra.unique122)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2344.groups R2344.strict
  · rw [show r.sourceIndex = 2388 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2344.tape R2344.word (canonical_masks LargeSpectra.data122 LargeSpectra.valid122 LargeSpectra.unique122 LargeSpectra.Tape122.bits LargeSpectra.Tape122.valid) R2344.groups
      R2344.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2344.weights by decide +kernel]
        exact R2344.endpoints_ok) (sorted_of_strict _ R2344.strict)

theorem row2345 : RowHistogram (V2K14MovingAffine18.part5[1]) := by
  let r := V2K14MovingAffine18.part5[1]
  let s := (LargeSpectra.data121.complete LargeSpectra.valid121 LargeSpectra.unique121)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2345.groups R2345.strict
  · rw [show r.sourceIndex = 2389 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2345.tape R2345.word (canonical_masks LargeSpectra.data121 LargeSpectra.valid121 LargeSpectra.unique121 LargeSpectra.Tape121.bits LargeSpectra.Tape121.valid) R2345.groups
      R2345.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2345.weights by decide +kernel]
        exact R2345.endpoints_ok) (sorted_of_strict _ R2345.strict)

theorem row2346 : RowHistogram (V2K14MovingAffine18.part5[2]) := by
  let r := V2K14MovingAffine18.part5[2]
  let s := (LargeSpectra.data275.complete LargeSpectra.valid275 LargeSpectra.unique275)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2346.groups R2346.strict
  · rw [show r.sourceIndex = 2390 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2346.tape R2346.word (canonical_masks LargeSpectra.data275 LargeSpectra.valid275 LargeSpectra.unique275 LargeSpectra.Tape275.bits LargeSpectra.Tape275.valid) R2346.groups
      R2346.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2346.weights by decide +kernel]
        exact R2346.endpoints_ok) (sorted_of_strict _ R2346.strict)

theorem row2347 : RowHistogram (V2K14MovingAffine18.part5[3]) := by
  let r := V2K14MovingAffine18.part5[3]
  let s := MidSpectra.shape36
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2347.groups R2347.strict
  · rw [show r.sourceIndex = 2391 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 209 R2347.tape R2347.word (explicit_masks _) R2347.groups
      R2347.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2347.weights by decide +kernel]
        exact R2347.endpoints_ok) (sorted_of_strict _ R2347.strict)

theorem row2348 : RowHistogram (V2K14MovingAffine18.part5[4]) := by
  let r := V2K14MovingAffine18.part5[4]
  let s := MidSpectra.shape103
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2348.groups R2348.strict
  · rw [show r.sourceIndex = 2392 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2348.tape R2348.word (explicit_masks _) R2348.groups
      R2348.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2348.weights by decide +kernel]
        exact R2348.endpoints_ok) (sorted_of_strict _ R2348.strict)

theorem row2349 : RowHistogram (V2K14MovingAffine18.part5[5]) := by
  let r := V2K14MovingAffine18.part5[5]
  let s := (LargeSpectra.data90.complete LargeSpectra.valid90 LargeSpectra.unique90)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2349.groups R2349.strict
  · rw [show r.sourceIndex = 2393 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2349.tape R2349.word (canonical_masks LargeSpectra.data90 LargeSpectra.valid90 LargeSpectra.unique90 LargeSpectra.Tape090.bits LargeSpectra.Tape090.valid) R2349.groups
      R2349.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2349.weights by decide +kernel]
        exact R2349.endpoints_ok) (sorted_of_strict _ R2349.strict)

theorem row2350 : RowHistogram (V2K14MovingAffine18.part5[6]) := by
  let r := V2K14MovingAffine18.part5[6]
  let s := (LargeSpectra.data74.complete LargeSpectra.valid74 LargeSpectra.unique74)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2350.groups R2350.strict
  · rw [show r.sourceIndex = 2394 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2350.tape R2350.word (canonical_masks LargeSpectra.data74 LargeSpectra.valid74 LargeSpectra.unique74 LargeSpectra.Tape074.bits LargeSpectra.Tape074.valid) R2350.groups
      R2350.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2350.weights by decide +kernel]
        exact R2350.endpoints_ok) (sorted_of_strict _ R2350.strict)

theorem row2351 : RowHistogram (V2K14MovingAffine18.part5[7]) := by
  let r := V2K14MovingAffine18.part5[7]
  let s := MidSpectra.shape7
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2351.groups R2351.strict
  · rw [show r.sourceIndex = 2395 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2351.tape R2351.word (explicit_masks _) R2351.groups
      R2351.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2351.weights by decide +kernel]
        exact R2351.endpoints_ok) (sorted_of_strict _ R2351.strict)

theorem V2K14GroupRows293_covered : ∀ r ∈ V2K14MovingAffine18.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2344
  · exact row2345
  · exact row2346
  · exact row2347
  · exact row2348
  · exact row2349
  · exact row2350
  · exact row2351

end DistinctCycleLengths.V2K14Moving.GroupChecks
