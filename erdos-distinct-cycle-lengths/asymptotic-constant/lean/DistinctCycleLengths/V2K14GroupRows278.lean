module
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2224
public import DistinctCycleLengths.V2K14LargeTape101
public import DistinctCycleLengths.V2K14GroupEvidence2225
public import DistinctCycleLengths.V2K14LargeTape004
public import DistinctCycleLengths.V2K14GroupEvidence2226
public import DistinctCycleLengths.V2K14MidShape110
public import DistinctCycleLengths.V2K14GroupEvidence2227
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence2228
public import DistinctCycleLengths.V2K14GroupEvidence2229
public import DistinctCycleLengths.V2K14GroupEvidence2230
public import DistinctCycleLengths.V2K14GroupEvidence2231
public import DistinctCycleLengths.V2K14MidShape032

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2224 : RowHistogram (V2K14MovingAffine17.part6[0]) := by
  let r := V2K14MovingAffine17.part6[0]
  let s := (LargeSpectra.data101.complete LargeSpectra.valid101 LargeSpectra.unique101)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2224.groups R2224.strict
  · rw [show r.sourceIndex = 2268 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2224.tape R2224.word (canonical_masks LargeSpectra.data101 LargeSpectra.valid101 LargeSpectra.unique101 LargeSpectra.Tape101.bits LargeSpectra.Tape101.valid) R2224.groups
      R2224.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2224.weights by decide +kernel]
        exact R2224.endpoints_ok) (sorted_of_strict _ R2224.strict)

theorem row2225 : RowHistogram (V2K14MovingAffine17.part6[1]) := by
  let r := V2K14MovingAffine17.part6[1]
  let s := (LargeSpectra.data4.complete LargeSpectra.valid4 LargeSpectra.unique4)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2225.groups R2225.strict
  · rw [show r.sourceIndex = 2269 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2225.tape R2225.word (canonical_masks LargeSpectra.data4 LargeSpectra.valid4 LargeSpectra.unique4 LargeSpectra.Tape004.bits LargeSpectra.Tape004.valid) R2225.groups
      R2225.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2225.weights by decide +kernel]
        exact R2225.endpoints_ok) (sorted_of_strict _ R2225.strict)

theorem row2226 : RowHistogram (V2K14MovingAffine17.part6[2]) := by
  let r := V2K14MovingAffine17.part6[2]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2226.groups R2226.strict
  · rw [show r.sourceIndex = 2270 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R2226.tape R2226.word (explicit_masks _) R2226.groups
      R2226.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2226.weights by decide +kernel]
        exact R2226.endpoints_ok) (sorted_of_strict _ R2226.strict)

theorem row2227 : RowHistogram (V2K14MovingAffine17.part6[3]) := by
  let r := V2K14MovingAffine17.part6[3]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2227.groups R2227.strict
  · rw [show r.sourceIndex = 2271 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2227.tape R2227.word (explicit_masks _) R2227.groups
      R2227.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2227.weights by decide +kernel]
        exact R2227.endpoints_ok) (sorted_of_strict _ R2227.strict)

theorem row2228 : RowHistogram (V2K14MovingAffine17.part6[4]) := by
  let r := V2K14MovingAffine17.part6[4]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2228.groups R2228.strict
  · rw [show r.sourceIndex = 2272 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2228.tape R2228.word (explicit_masks _) R2228.groups
      R2228.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2228.weights by decide +kernel]
        exact R2228.endpoints_ok) (sorted_of_strict _ R2228.strict)

theorem row2229 : RowHistogram (V2K14MovingAffine17.part6[5]) := by
  let r := V2K14MovingAffine17.part6[5]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2229.groups R2229.strict
  · rw [show r.sourceIndex = 2273 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2229.tape R2229.word (explicit_masks _) R2229.groups
      R2229.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2229.weights by decide +kernel]
        exact R2229.endpoints_ok) (sorted_of_strict _ R2229.strict)

theorem row2230 : RowHistogram (V2K14MovingAffine17.part6[6]) := by
  let r := V2K14MovingAffine17.part6[6]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2230.groups R2230.strict
  · rw [show r.sourceIndex = 2274 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2230.tape R2230.word (explicit_masks _) R2230.groups
      R2230.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2230.weights by decide +kernel]
        exact R2230.endpoints_ok) (sorted_of_strict _ R2230.strict)

theorem row2231 : RowHistogram (V2K14MovingAffine17.part6[7]) := by
  let r := V2K14MovingAffine17.part6[7]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2231.groups R2231.strict
  · rw [show r.sourceIndex = 2275 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R2231.tape R2231.word (explicit_masks _) R2231.groups
      R2231.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2231.weights by decide +kernel]
        exact R2231.endpoints_ok) (sorted_of_strict _ R2231.strict)

theorem V2K14GroupRows278_covered : ∀ r ∈ V2K14MovingAffine17.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2224
  · exact row2225
  · exact row2226
  · exact row2227
  · exact row2228
  · exact row2229
  · exact row2230
  · exact row2231

end DistinctCycleLengths.V2K14Moving.GroupChecks
