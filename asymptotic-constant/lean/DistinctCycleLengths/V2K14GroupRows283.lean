module
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2264
public import DistinctCycleLengths.V2K14LargeTape274
public import DistinctCycleLengths.V2K14GroupEvidence2265
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence2266
public import DistinctCycleLengths.V2K14MidShape024
public import DistinctCycleLengths.V2K14GroupEvidence2267
public import DistinctCycleLengths.V2K14LargeTape004
public import DistinctCycleLengths.V2K14GroupEvidence2268
public import DistinctCycleLengths.V2K14LargeTape058
public import DistinctCycleLengths.V2K14GroupEvidence2269
public import DistinctCycleLengths.V2K14MidShape105
public import DistinctCycleLengths.V2K14GroupEvidence2270
public import DistinctCycleLengths.V2K14LargeTape320
public import DistinctCycleLengths.V2K14GroupEvidence2271
public import DistinctCycleLengths.V2K14MidShape127

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2264 : RowHistogram (V2K14MovingAffine17.part11[0]) := by
  let r := V2K14MovingAffine17.part11[0]
  let s := (LargeSpectra.data274.complete LargeSpectra.valid274 LargeSpectra.unique274)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2264.groups R2264.strict
  · rw [show r.sourceIndex = 2308 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2264.tape R2264.word (canonical_masks LargeSpectra.data274 LargeSpectra.valid274 LargeSpectra.unique274 LargeSpectra.Tape274.bits LargeSpectra.Tape274.valid) R2264.groups
      R2264.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2264.weights by decide +kernel]
        exact R2264.endpoints_ok) (sorted_of_strict _ R2264.strict)

theorem row2265 : RowHistogram (V2K14MovingAffine17.part11[1]) := by
  let r := V2K14MovingAffine17.part11[1]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2265.groups R2265.strict
  · rw [show r.sourceIndex = 2309 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2265.tape R2265.word (explicit_masks _) R2265.groups
      R2265.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2265.weights by decide +kernel]
        exact R2265.endpoints_ok) (sorted_of_strict _ R2265.strict)

theorem row2266 : RowHistogram (V2K14MovingAffine17.part11[2]) := by
  let r := V2K14MovingAffine17.part11[2]
  let s := MidSpectra.shape24
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2266.groups R2266.strict
  · rw [show r.sourceIndex = 2310 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 95 R2266.tape R2266.word (explicit_masks _) R2266.groups
      R2266.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2266.weights by decide +kernel]
        exact R2266.endpoints_ok) (sorted_of_strict _ R2266.strict)

theorem row2267 : RowHistogram (V2K14MovingAffine17.part11[3]) := by
  let r := V2K14MovingAffine17.part11[3]
  let s := (LargeSpectra.data4.complete LargeSpectra.valid4 LargeSpectra.unique4)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2267.groups R2267.strict
  · rw [show r.sourceIndex = 2311 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2267.tape R2267.word (canonical_masks LargeSpectra.data4 LargeSpectra.valid4 LargeSpectra.unique4 LargeSpectra.Tape004.bits LargeSpectra.Tape004.valid) R2267.groups
      R2267.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2267.weights by decide +kernel]
        exact R2267.endpoints_ok) (sorted_of_strict _ R2267.strict)

theorem row2268 : RowHistogram (V2K14MovingAffine17.part11[4]) := by
  let r := V2K14MovingAffine17.part11[4]
  let s := (LargeSpectra.data58.complete LargeSpectra.valid58 LargeSpectra.unique58)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2268.groups R2268.strict
  · rw [show r.sourceIndex = 2312 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2268.tape R2268.word (canonical_masks LargeSpectra.data58 LargeSpectra.valid58 LargeSpectra.unique58 LargeSpectra.Tape058.bits LargeSpectra.Tape058.valid) R2268.groups
      R2268.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2268.weights by decide +kernel]
        exact R2268.endpoints_ok) (sorted_of_strict _ R2268.strict)

theorem row2269 : RowHistogram (V2K14MovingAffine17.part11[5]) := by
  let r := V2K14MovingAffine17.part11[5]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2269.groups R2269.strict
  · rw [show r.sourceIndex = 2313 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2269.tape R2269.word (explicit_masks _) R2269.groups
      R2269.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2269.weights by decide +kernel]
        exact R2269.endpoints_ok) (sorted_of_strict _ R2269.strict)

theorem row2270 : RowHistogram (V2K14MovingAffine17.part11[6]) := by
  let r := V2K14MovingAffine17.part11[6]
  let s := (LargeSpectra.data320.complete LargeSpectra.valid320 LargeSpectra.unique320)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2270.groups R2270.strict
  · rw [show r.sourceIndex = 2314 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2270.tape R2270.word (canonical_masks LargeSpectra.data320 LargeSpectra.valid320 LargeSpectra.unique320 LargeSpectra.Tape320.bits LargeSpectra.Tape320.valid) R2270.groups
      R2270.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2270.weights by decide +kernel]
        exact R2270.endpoints_ok) (sorted_of_strict _ R2270.strict)

theorem row2271 : RowHistogram (V2K14MovingAffine17.part11[7]) := by
  let r := V2K14MovingAffine17.part11[7]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2271.groups R2271.strict
  · rw [show r.sourceIndex = 2315 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2271.tape R2271.word (explicit_masks _) R2271.groups
      R2271.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2271.weights by decide +kernel]
        exact R2271.endpoints_ok) (sorted_of_strict _ R2271.strict)

theorem V2K14GroupRows283_covered : ∀ r ∈ V2K14MovingAffine17.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2264
  · exact row2265
  · exact row2266
  · exact row2267
  · exact row2268
  · exact row2269
  · exact row2270
  · exact row2271

end DistinctCycleLengths.V2K14Moving.GroupChecks
