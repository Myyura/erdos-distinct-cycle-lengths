module
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2216
public import DistinctCycleLengths.V2K14LargeTape004
public import DistinctCycleLengths.V2K14GroupEvidence2217
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14GroupEvidence2218
public import DistinctCycleLengths.V2K14GroupEvidence2219
public import DistinctCycleLengths.V2K14GroupEvidence2220
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence2221
public import DistinctCycleLengths.V2K14LargeTape028
public import DistinctCycleLengths.V2K14GroupEvidence2222
public import DistinctCycleLengths.V2K14GroupEvidence2223
public import DistinctCycleLengths.V2K14LargeTape058

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2216 : RowHistogram (V2K14MovingAffine17.part5[0]) := by
  let r := V2K14MovingAffine17.part5[0]
  let s := (LargeSpectra.data4.complete LargeSpectra.valid4 LargeSpectra.unique4)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2216.groups R2216.strict
  · rw [show r.sourceIndex = 2260 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2216.tape R2216.word (canonical_masks LargeSpectra.data4 LargeSpectra.valid4 LargeSpectra.unique4 LargeSpectra.Tape004.bits LargeSpectra.Tape004.valid) R2216.groups
      R2216.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2216.weights by decide +kernel]
        exact R2216.endpoints_ok) (sorted_of_strict _ R2216.strict)

theorem row2217 : RowHistogram (V2K14MovingAffine17.part5[1]) := by
  let r := V2K14MovingAffine17.part5[1]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2217.groups R2217.strict
  · rw [show r.sourceIndex = 2261 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R2217.tape R2217.word (explicit_masks _) R2217.groups
      R2217.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2217.weights by decide +kernel]
        exact R2217.endpoints_ok) (sorted_of_strict _ R2217.strict)

theorem row2218 : RowHistogram (V2K14MovingAffine17.part5[2]) := by
  let r := V2K14MovingAffine17.part5[2]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2218.groups R2218.strict
  · rw [show r.sourceIndex = 2262 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R2218.tape R2218.word (explicit_masks _) R2218.groups
      R2218.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2218.weights by decide +kernel]
        exact R2218.endpoints_ok) (sorted_of_strict _ R2218.strict)

theorem row2219 : RowHistogram (V2K14MovingAffine17.part5[3]) := by
  let r := V2K14MovingAffine17.part5[3]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2219.groups R2219.strict
  · rw [show r.sourceIndex = 2263 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R2219.tape R2219.word (explicit_masks _) R2219.groups
      R2219.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2219.weights by decide +kernel]
        exact R2219.endpoints_ok) (sorted_of_strict _ R2219.strict)

theorem row2220 : RowHistogram (V2K14MovingAffine17.part5[4]) := by
  let r := V2K14MovingAffine17.part5[4]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2220.groups R2220.strict
  · rw [show r.sourceIndex = 2264 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2220.tape R2220.word (explicit_masks _) R2220.groups
      R2220.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2220.weights by decide +kernel]
        exact R2220.endpoints_ok) (sorted_of_strict _ R2220.strict)

theorem row2221 : RowHistogram (V2K14MovingAffine17.part5[5]) := by
  let r := V2K14MovingAffine17.part5[5]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2221.groups R2221.strict
  · rw [show r.sourceIndex = 2265 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2221.tape R2221.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R2221.groups
      R2221.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2221.weights by decide +kernel]
        exact R2221.endpoints_ok) (sorted_of_strict _ R2221.strict)

theorem row2222 : RowHistogram (V2K14MovingAffine17.part5[6]) := by
  let r := V2K14MovingAffine17.part5[6]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2222.groups R2222.strict
  · rw [show r.sourceIndex = 2266 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2222.tape R2222.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R2222.groups
      R2222.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2222.weights by decide +kernel]
        exact R2222.endpoints_ok) (sorted_of_strict _ R2222.strict)

theorem row2223 : RowHistogram (V2K14MovingAffine17.part5[7]) := by
  let r := V2K14MovingAffine17.part5[7]
  let s := (LargeSpectra.data58.complete LargeSpectra.valid58 LargeSpectra.unique58)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2223.groups R2223.strict
  · rw [show r.sourceIndex = 2267 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2223.tape R2223.word (canonical_masks LargeSpectra.data58 LargeSpectra.valid58 LargeSpectra.unique58 LargeSpectra.Tape058.bits LargeSpectra.Tape058.valid) R2223.groups
      R2223.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2223.weights by decide +kernel]
        exact R2223.endpoints_ok) (sorted_of_strict _ R2223.strict)

theorem V2K14GroupRows277_covered : ∀ r ∈ V2K14MovingAffine17.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2216
  · exact row2217
  · exact row2218
  · exact row2219
  · exact row2220
  · exact row2221
  · exact row2222
  · exact row2223

end DistinctCycleLengths.V2K14Moving.GroupChecks
