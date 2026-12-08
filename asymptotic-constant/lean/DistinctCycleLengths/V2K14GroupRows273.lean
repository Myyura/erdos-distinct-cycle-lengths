module
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2184
public import DistinctCycleLengths.V2K14LargeTape028
public import DistinctCycleLengths.V2K14GroupEvidence2185
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence2186
public import DistinctCycleLengths.V2K14GroupEvidence2187
public import DistinctCycleLengths.V2K14GroupEvidence2188
public import DistinctCycleLengths.V2K14GroupEvidence2189
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence2190
public import DistinctCycleLengths.V2K14GroupEvidence2191

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2184 : RowHistogram (V2K14MovingAffine17.part1[0]) := by
  let r := V2K14MovingAffine17.part1[0]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2184.groups R2184.strict
  · rw [show r.sourceIndex = 2228 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2184.tape R2184.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R2184.groups
      R2184.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2184.weights by decide +kernel]
        exact R2184.endpoints_ok) (sorted_of_strict _ R2184.strict)

theorem row2185 : RowHistogram (V2K14MovingAffine17.part1[1]) := by
  let r := V2K14MovingAffine17.part1[1]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2185.groups R2185.strict
  · rw [show r.sourceIndex = 2229 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2185.tape R2185.word (explicit_masks _) R2185.groups
      R2185.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2185.weights by decide +kernel]
        exact R2185.endpoints_ok) (sorted_of_strict _ R2185.strict)

theorem row2186 : RowHistogram (V2K14MovingAffine17.part1[2]) := by
  let r := V2K14MovingAffine17.part1[2]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2186.groups R2186.strict
  · rw [show r.sourceIndex = 2230 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2186.tape R2186.word (explicit_masks _) R2186.groups
      R2186.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2186.weights by decide +kernel]
        exact R2186.endpoints_ok) (sorted_of_strict _ R2186.strict)

theorem row2187 : RowHistogram (V2K14MovingAffine17.part1[3]) := by
  let r := V2K14MovingAffine17.part1[3]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2187.groups R2187.strict
  · rw [show r.sourceIndex = 2231 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2187.tape R2187.word (explicit_masks _) R2187.groups
      R2187.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2187.weights by decide +kernel]
        exact R2187.endpoints_ok) (sorted_of_strict _ R2187.strict)

theorem row2188 : RowHistogram (V2K14MovingAffine17.part1[4]) := by
  let r := V2K14MovingAffine17.part1[4]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2188.groups R2188.strict
  · rw [show r.sourceIndex = 2232 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2188.tape R2188.word (explicit_masks _) R2188.groups
      R2188.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2188.weights by decide +kernel]
        exact R2188.endpoints_ok) (sorted_of_strict _ R2188.strict)

theorem row2189 : RowHistogram (V2K14MovingAffine17.part1[5]) := by
  let r := V2K14MovingAffine17.part1[5]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2189.groups R2189.strict
  · rw [show r.sourceIndex = 2233 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2189.tape R2189.word (explicit_masks _) R2189.groups
      R2189.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2189.weights by decide +kernel]
        exact R2189.endpoints_ok) (sorted_of_strict _ R2189.strict)

theorem row2190 : RowHistogram (V2K14MovingAffine17.part1[6]) := by
  let r := V2K14MovingAffine17.part1[6]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2190.groups R2190.strict
  · rw [show r.sourceIndex = 2234 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2190.tape R2190.word (explicit_masks _) R2190.groups
      R2190.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2190.weights by decide +kernel]
        exact R2190.endpoints_ok) (sorted_of_strict _ R2190.strict)

theorem row2191 : RowHistogram (V2K14MovingAffine17.part1[7]) := by
  let r := V2K14MovingAffine17.part1[7]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2191.groups R2191.strict
  · rw [show r.sourceIndex = 2235 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2191.tape R2191.word (explicit_masks _) R2191.groups
      R2191.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2191.weights by decide +kernel]
        exact R2191.endpoints_ok) (sorted_of_strict _ R2191.strict)

theorem V2K14GroupRows273_covered : ∀ r ∈ V2K14MovingAffine17.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2184
  · exact row2185
  · exact row2186
  · exact row2187
  · exact row2188
  · exact row2189
  · exact row2190
  · exact row2191

end DistinctCycleLengths.V2K14Moving.GroupChecks
