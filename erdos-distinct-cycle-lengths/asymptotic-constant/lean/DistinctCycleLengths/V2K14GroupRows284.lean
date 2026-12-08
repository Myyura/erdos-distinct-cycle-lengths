module
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2272
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence2273
public import DistinctCycleLengths.V2K14GroupEvidence2274
public import DistinctCycleLengths.V2K14LargeTape193
public import DistinctCycleLengths.V2K14GroupEvidence2275
public import DistinctCycleLengths.V2K14LargeTape066
public import DistinctCycleLengths.V2K14GroupEvidence2276
public import DistinctCycleLengths.V2K14GroupEvidence2277
public import DistinctCycleLengths.V2K14LargeTape162
public import DistinctCycleLengths.V2K14GroupEvidence2278
public import DistinctCycleLengths.V2K14LargeTape150
public import DistinctCycleLengths.V2K14GroupEvidence2279
public import DistinctCycleLengths.V2K14LargeTape179

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2272 : RowHistogram (V2K14MovingAffine17.part12[0]) := by
  let r := V2K14MovingAffine17.part12[0]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2272.groups R2272.strict
  · rw [show r.sourceIndex = 2316 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2272.tape R2272.word (explicit_masks _) R2272.groups
      R2272.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2272.weights by decide +kernel]
        exact R2272.endpoints_ok) (sorted_of_strict _ R2272.strict)

theorem row2273 : RowHistogram (V2K14MovingAffine17.part12[1]) := by
  let r := V2K14MovingAffine17.part12[1]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2273.groups R2273.strict
  · rw [show r.sourceIndex = 2317 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2273.tape R2273.word (explicit_masks _) R2273.groups
      R2273.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2273.weights by decide +kernel]
        exact R2273.endpoints_ok) (sorted_of_strict _ R2273.strict)

theorem row2274 : RowHistogram (V2K14MovingAffine17.part12[2]) := by
  let r := V2K14MovingAffine17.part12[2]
  let s := (LargeSpectra.data193.complete LargeSpectra.valid193 LargeSpectra.unique193)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2274.groups R2274.strict
  · rw [show r.sourceIndex = 2318 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2274.tape R2274.word (canonical_masks LargeSpectra.data193 LargeSpectra.valid193 LargeSpectra.unique193 LargeSpectra.Tape193.bits LargeSpectra.Tape193.valid) R2274.groups
      R2274.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2274.weights by decide +kernel]
        exact R2274.endpoints_ok) (sorted_of_strict _ R2274.strict)

theorem row2275 : RowHistogram (V2K14MovingAffine17.part12[3]) := by
  let r := V2K14MovingAffine17.part12[3]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2275.groups R2275.strict
  · rw [show r.sourceIndex = 2319 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2275.tape R2275.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2275.groups
      R2275.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2275.weights by decide +kernel]
        exact R2275.endpoints_ok) (sorted_of_strict _ R2275.strict)

theorem row2276 : RowHistogram (V2K14MovingAffine17.part12[4]) := by
  let r := V2K14MovingAffine17.part12[4]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2276.groups R2276.strict
  · rw [show r.sourceIndex = 2320 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2276.tape R2276.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2276.groups
      R2276.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2276.weights by decide +kernel]
        exact R2276.endpoints_ok) (sorted_of_strict _ R2276.strict)

theorem row2277 : RowHistogram (V2K14MovingAffine17.part12[5]) := by
  let r := V2K14MovingAffine17.part12[5]
  let s := (LargeSpectra.data162.complete LargeSpectra.valid162 LargeSpectra.unique162)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2277.groups R2277.strict
  · rw [show r.sourceIndex = 2321 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2277.tape R2277.word (canonical_masks LargeSpectra.data162 LargeSpectra.valid162 LargeSpectra.unique162 LargeSpectra.Tape162.bits LargeSpectra.Tape162.valid) R2277.groups
      R2277.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2277.weights by decide +kernel]
        exact R2277.endpoints_ok) (sorted_of_strict _ R2277.strict)

theorem row2278 : RowHistogram (V2K14MovingAffine17.part12[6]) := by
  let r := V2K14MovingAffine17.part12[6]
  let s := (LargeSpectra.data150.complete LargeSpectra.valid150 LargeSpectra.unique150)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2278.groups R2278.strict
  · rw [show r.sourceIndex = 2322 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2278.tape R2278.word (canonical_masks LargeSpectra.data150 LargeSpectra.valid150 LargeSpectra.unique150 LargeSpectra.Tape150.bits LargeSpectra.Tape150.valid) R2278.groups
      R2278.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2278.weights by decide +kernel]
        exact R2278.endpoints_ok) (sorted_of_strict _ R2278.strict)

theorem row2279 : RowHistogram (V2K14MovingAffine17.part12[7]) := by
  let r := V2K14MovingAffine17.part12[7]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2279.groups R2279.strict
  · rw [show r.sourceIndex = 2323 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2279.tape R2279.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2279.groups
      R2279.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2279.weights by decide +kernel]
        exact R2279.endpoints_ok) (sorted_of_strict _ R2279.strict)

theorem V2K14GroupRows284_covered : ∀ r ∈ V2K14MovingAffine17.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2272
  · exact row2273
  · exact row2274
  · exact row2275
  · exact row2276
  · exact row2277
  · exact row2278
  · exact row2279

end DistinctCycleLengths.V2K14Moving.GroupChecks
