module
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2232
public import DistinctCycleLengths.V2K14MidShape001
public import DistinctCycleLengths.V2K14GroupEvidence2233
public import DistinctCycleLengths.V2K14LargeTape096
public import DistinctCycleLengths.V2K14GroupEvidence2234
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence2235
public import DistinctCycleLengths.V2K14GroupEvidence2236
public import DistinctCycleLengths.V2K14LargeTape165
public import DistinctCycleLengths.V2K14GroupEvidence2237
public import DistinctCycleLengths.V2K14MidShape000
public import DistinctCycleLengths.V2K14GroupEvidence2238
public import DistinctCycleLengths.V2K14GroupEvidence2239
public import DistinctCycleLengths.V2K14MidShape135

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2232 : RowHistogram (V2K14MovingAffine17.part7[0]) := by
  let r := V2K14MovingAffine17.part7[0]
  let s := MidSpectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2232.groups R2232.strict
  · rw [show r.sourceIndex = 2276 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2232.tape R2232.word (explicit_masks _) R2232.groups
      R2232.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2232.weights by decide +kernel]
        exact R2232.endpoints_ok) (sorted_of_strict _ R2232.strict)

theorem row2233 : RowHistogram (V2K14MovingAffine17.part7[1]) := by
  let r := V2K14MovingAffine17.part7[1]
  let s := (LargeSpectra.data96.complete LargeSpectra.valid96 LargeSpectra.unique96)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2233.groups R2233.strict
  · rw [show r.sourceIndex = 2277 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2233.tape R2233.word (canonical_masks LargeSpectra.data96 LargeSpectra.valid96 LargeSpectra.unique96 LargeSpectra.Tape096.bits LargeSpectra.Tape096.valid) R2233.groups
      R2233.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2233.weights by decide +kernel]
        exact R2233.endpoints_ok) (sorted_of_strict _ R2233.strict)

theorem row2234 : RowHistogram (V2K14MovingAffine17.part7[2]) := by
  let r := V2K14MovingAffine17.part7[2]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2234.groups R2234.strict
  · rw [show r.sourceIndex = 2278 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2234.tape R2234.word (explicit_masks _) R2234.groups
      R2234.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2234.weights by decide +kernel]
        exact R2234.endpoints_ok) (sorted_of_strict _ R2234.strict)

theorem row2235 : RowHistogram (V2K14MovingAffine17.part7[3]) := by
  let r := V2K14MovingAffine17.part7[3]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2235.groups R2235.strict
  · rw [show r.sourceIndex = 2279 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2235.tape R2235.word (explicit_masks _) R2235.groups
      R2235.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2235.weights by decide +kernel]
        exact R2235.endpoints_ok) (sorted_of_strict _ R2235.strict)

theorem row2236 : RowHistogram (V2K14MovingAffine17.part7[4]) := by
  let r := V2K14MovingAffine17.part7[4]
  let s := (LargeSpectra.data165.complete LargeSpectra.valid165 LargeSpectra.unique165)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2236.groups R2236.strict
  · rw [show r.sourceIndex = 2280 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2236.tape R2236.word (canonical_masks LargeSpectra.data165 LargeSpectra.valid165 LargeSpectra.unique165 LargeSpectra.Tape165.bits LargeSpectra.Tape165.valid) R2236.groups
      R2236.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2236.weights by decide +kernel]
        exact R2236.endpoints_ok) (sorted_of_strict _ R2236.strict)

theorem row2237 : RowHistogram (V2K14MovingAffine17.part7[5]) := by
  let r := V2K14MovingAffine17.part7[5]
  let s := MidSpectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2237.groups R2237.strict
  · rw [show r.sourceIndex = 2281 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2237.tape R2237.word (explicit_masks _) R2237.groups
      R2237.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2237.weights by decide +kernel]
        exact R2237.endpoints_ok) (sorted_of_strict _ R2237.strict)

theorem row2238 : RowHistogram (V2K14MovingAffine17.part7[6]) := by
  let r := V2K14MovingAffine17.part7[6]
  let s := MidSpectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2238.groups R2238.strict
  · rw [show r.sourceIndex = 2282 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2238.tape R2238.word (explicit_masks _) R2238.groups
      R2238.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2238.weights by decide +kernel]
        exact R2238.endpoints_ok) (sorted_of_strict _ R2238.strict)

theorem row2239 : RowHistogram (V2K14MovingAffine17.part7[7]) := by
  let r := V2K14MovingAffine17.part7[7]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2239.groups R2239.strict
  · rw [show r.sourceIndex = 2283 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2239.tape R2239.word (explicit_masks _) R2239.groups
      R2239.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2239.weights by decide +kernel]
        exact R2239.endpoints_ok) (sorted_of_strict _ R2239.strict)

theorem V2K14GroupRows279_covered : ∀ r ∈ V2K14MovingAffine17.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2232
  · exact row2233
  · exact row2234
  · exact row2235
  · exact row2236
  · exact row2237
  · exact row2238
  · exact row2239

end DistinctCycleLengths.V2K14Moving.GroupChecks
