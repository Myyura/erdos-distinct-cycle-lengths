module
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2208
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14GroupEvidence2209
public import DistinctCycleLengths.V2K14LargeTape058
public import DistinctCycleLengths.V2K14GroupEvidence2210
public import DistinctCycleLengths.V2K14GroupEvidence2211
public import DistinctCycleLengths.V2K14GroupEvidence2212
public import DistinctCycleLengths.V2K14LargeTape193
public import DistinctCycleLengths.V2K14GroupEvidence2213
public import DistinctCycleLengths.V2K14LargeTape146
public import DistinctCycleLengths.V2K14GroupEvidence2214
public import DistinctCycleLengths.V2K14GroupEvidence2215
public import DistinctCycleLengths.V2K14MidShape010

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2208 : RowHistogram (V2K14MovingAffine17.part4[0]) := by
  let r := V2K14MovingAffine17.part4[0]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2208.groups R2208.strict
  · rw [show r.sourceIndex = 2252 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R2208.tape R2208.word (explicit_masks _) R2208.groups
      R2208.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2208.weights by decide +kernel]
        exact R2208.endpoints_ok) (sorted_of_strict _ R2208.strict)

theorem row2209 : RowHistogram (V2K14MovingAffine17.part4[1]) := by
  let r := V2K14MovingAffine17.part4[1]
  let s := (LargeSpectra.data58.complete LargeSpectra.valid58 LargeSpectra.unique58)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2209.groups R2209.strict
  · rw [show r.sourceIndex = 2253 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2209.tape R2209.word (canonical_masks LargeSpectra.data58 LargeSpectra.valid58 LargeSpectra.unique58 LargeSpectra.Tape058.bits LargeSpectra.Tape058.valid) R2209.groups
      R2209.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2209.weights by decide +kernel]
        exact R2209.endpoints_ok) (sorted_of_strict _ R2209.strict)

theorem row2210 : RowHistogram (V2K14MovingAffine17.part4[2]) := by
  let r := V2K14MovingAffine17.part4[2]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2210.groups R2210.strict
  · rw [show r.sourceIndex = 2254 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R2210.tape R2210.word (explicit_masks _) R2210.groups
      R2210.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2210.weights by decide +kernel]
        exact R2210.endpoints_ok) (sorted_of_strict _ R2210.strict)

theorem row2211 : RowHistogram (V2K14MovingAffine17.part4[3]) := by
  let r := V2K14MovingAffine17.part4[3]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2211.groups R2211.strict
  · rw [show r.sourceIndex = 2255 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R2211.tape R2211.word (explicit_masks _) R2211.groups
      R2211.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2211.weights by decide +kernel]
        exact R2211.endpoints_ok) (sorted_of_strict _ R2211.strict)

theorem row2212 : RowHistogram (V2K14MovingAffine17.part4[4]) := by
  let r := V2K14MovingAffine17.part4[4]
  let s := (LargeSpectra.data193.complete LargeSpectra.valid193 LargeSpectra.unique193)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2212.groups R2212.strict
  · rw [show r.sourceIndex = 2256 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2212.tape R2212.word (canonical_masks LargeSpectra.data193 LargeSpectra.valid193 LargeSpectra.unique193 LargeSpectra.Tape193.bits LargeSpectra.Tape193.valid) R2212.groups
      R2212.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2212.weights by decide +kernel]
        exact R2212.endpoints_ok) (sorted_of_strict _ R2212.strict)

theorem row2213 : RowHistogram (V2K14MovingAffine17.part4[5]) := by
  let r := V2K14MovingAffine17.part4[5]
  let s := (LargeSpectra.data146.complete LargeSpectra.valid146 LargeSpectra.unique146)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2213.groups R2213.strict
  · rw [show r.sourceIndex = 2257 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2213.tape R2213.word (canonical_masks LargeSpectra.data146 LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid) R2213.groups
      R2213.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2213.weights by decide +kernel]
        exact R2213.endpoints_ok) (sorted_of_strict _ R2213.strict)

theorem row2214 : RowHistogram (V2K14MovingAffine17.part4[6]) := by
  let r := V2K14MovingAffine17.part4[6]
  let s := (LargeSpectra.data146.complete LargeSpectra.valid146 LargeSpectra.unique146)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2214.groups R2214.strict
  · rw [show r.sourceIndex = 2258 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2214.tape R2214.word (canonical_masks LargeSpectra.data146 LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid) R2214.groups
      R2214.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2214.weights by decide +kernel]
        exact R2214.endpoints_ok) (sorted_of_strict _ R2214.strict)

theorem row2215 : RowHistogram (V2K14MovingAffine17.part4[7]) := by
  let r := V2K14MovingAffine17.part4[7]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2215.groups R2215.strict
  · rw [show r.sourceIndex = 2259 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2215.tape R2215.word (explicit_masks _) R2215.groups
      R2215.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2215.weights by decide +kernel]
        exact R2215.endpoints_ok) (sorted_of_strict _ R2215.strict)

theorem V2K14GroupRows276_covered : ∀ r ∈ V2K14MovingAffine17.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2208
  · exact row2209
  · exact row2210
  · exact row2211
  · exact row2212
  · exact row2213
  · exact row2214
  · exact row2215

end DistinctCycleLengths.V2K14Moving.GroupChecks
