module
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2192
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14GroupEvidence2193
public import DistinctCycleLengths.V2K14MidShape024
public import DistinctCycleLengths.V2K14GroupEvidence2194
public import DistinctCycleLengths.V2K14GroupEvidence2195
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence2196
public import DistinctCycleLengths.V2K14GroupEvidence2197
public import DistinctCycleLengths.V2K14LargeTape146
public import DistinctCycleLengths.V2K14GroupEvidence2198
public import DistinctCycleLengths.V2K14LargeTape193
public import DistinctCycleLengths.V2K14GroupEvidence2199

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2192 : RowHistogram (V2K14MovingAffine17.part2[0]) := by
  let r := V2K14MovingAffine17.part2[0]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2192.groups R2192.strict
  · rw [show r.sourceIndex = 2236 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R2192.tape R2192.word (explicit_masks _) R2192.groups
      R2192.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2192.weights by decide +kernel]
        exact R2192.endpoints_ok) (sorted_of_strict _ R2192.strict)

theorem row2193 : RowHistogram (V2K14MovingAffine17.part2[1]) := by
  let r := V2K14MovingAffine17.part2[1]
  let s := MidSpectra.shape24
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2193.groups R2193.strict
  · rw [show r.sourceIndex = 2237 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 95 R2193.tape R2193.word (explicit_masks _) R2193.groups
      R2193.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2193.weights by decide +kernel]
        exact R2193.endpoints_ok) (sorted_of_strict _ R2193.strict)

theorem row2194 : RowHistogram (V2K14MovingAffine17.part2[2]) := by
  let r := V2K14MovingAffine17.part2[2]
  let s := MidSpectra.shape24
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2194.groups R2194.strict
  · rw [show r.sourceIndex = 2238 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 95 R2194.tape R2194.word (explicit_masks _) R2194.groups
      R2194.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2194.weights by decide +kernel]
        exact R2194.endpoints_ok) (sorted_of_strict _ R2194.strict)

theorem row2195 : RowHistogram (V2K14MovingAffine17.part2[3]) := by
  let r := V2K14MovingAffine17.part2[3]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2195.groups R2195.strict
  · rw [show r.sourceIndex = 2239 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2195.tape R2195.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2195.groups
      R2195.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2195.weights by decide +kernel]
        exact R2195.endpoints_ok) (sorted_of_strict _ R2195.strict)

theorem row2196 : RowHistogram (V2K14MovingAffine17.part2[4]) := by
  let r := V2K14MovingAffine17.part2[4]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2196.groups R2196.strict
  · rw [show r.sourceIndex = 2240 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2196.tape R2196.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2196.groups
      R2196.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2196.weights by decide +kernel]
        exact R2196.endpoints_ok) (sorted_of_strict _ R2196.strict)

theorem row2197 : RowHistogram (V2K14MovingAffine17.part2[5]) := by
  let r := V2K14MovingAffine17.part2[5]
  let s := (LargeSpectra.data146.complete LargeSpectra.valid146 LargeSpectra.unique146)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2197.groups R2197.strict
  · rw [show r.sourceIndex = 2241 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2197.tape R2197.word (canonical_masks LargeSpectra.data146 LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid) R2197.groups
      R2197.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2197.weights by decide +kernel]
        exact R2197.endpoints_ok) (sorted_of_strict _ R2197.strict)

theorem row2198 : RowHistogram (V2K14MovingAffine17.part2[6]) := by
  let r := V2K14MovingAffine17.part2[6]
  let s := (LargeSpectra.data193.complete LargeSpectra.valid193 LargeSpectra.unique193)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2198.groups R2198.strict
  · rw [show r.sourceIndex = 2242 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2198.tape R2198.word (canonical_masks LargeSpectra.data193 LargeSpectra.valid193 LargeSpectra.unique193 LargeSpectra.Tape193.bits LargeSpectra.Tape193.valid) R2198.groups
      R2198.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2198.weights by decide +kernel]
        exact R2198.endpoints_ok) (sorted_of_strict _ R2198.strict)

theorem row2199 : RowHistogram (V2K14MovingAffine17.part2[7]) := by
  let r := V2K14MovingAffine17.part2[7]
  let s := (LargeSpectra.data193.complete LargeSpectra.valid193 LargeSpectra.unique193)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2199.groups R2199.strict
  · rw [show r.sourceIndex = 2243 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2199.tape R2199.word (canonical_masks LargeSpectra.data193 LargeSpectra.valid193 LargeSpectra.unique193 LargeSpectra.Tape193.bits LargeSpectra.Tape193.valid) R2199.groups
      R2199.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2199.weights by decide +kernel]
        exact R2199.endpoints_ok) (sorted_of_strict _ R2199.strict)

theorem V2K14GroupRows274_covered : ∀ r ∈ V2K14MovingAffine17.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2192
  · exact row2193
  · exact row2194
  · exact row2195
  · exact row2196
  · exact row2197
  · exact row2198
  · exact row2199

end DistinctCycleLengths.V2K14Moving.GroupChecks
