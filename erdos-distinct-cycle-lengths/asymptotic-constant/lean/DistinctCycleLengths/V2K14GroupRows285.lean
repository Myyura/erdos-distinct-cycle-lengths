module
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2280
public import DistinctCycleLengths.V2K14LargeTape179
public import DistinctCycleLengths.V2K14GroupEvidence2281
public import DistinctCycleLengths.V2K14GroupEvidence2282
public import DistinctCycleLengths.V2K14GroupEvidence2283
public import DistinctCycleLengths.V2K14GroupEvidence2284
public import DistinctCycleLengths.V2K14LargeTape145
public import DistinctCycleLengths.V2K14GroupEvidence2285
public import DistinctCycleLengths.V2K14GroupEvidence2286
public import DistinctCycleLengths.V2K14GroupEvidence2287
public import DistinctCycleLengths.V2K14LargeTape118

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2280 : RowHistogram (V2K14MovingAffine17.part13[0]) := by
  let r := V2K14MovingAffine17.part13[0]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2280.groups R2280.strict
  · rw [show r.sourceIndex = 2324 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2280.tape R2280.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2280.groups
      R2280.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2280.weights by decide +kernel]
        exact R2280.endpoints_ok) (sorted_of_strict _ R2280.strict)

theorem row2281 : RowHistogram (V2K14MovingAffine17.part13[1]) := by
  let r := V2K14MovingAffine17.part13[1]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2281.groups R2281.strict
  · rw [show r.sourceIndex = 2325 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2281.tape R2281.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2281.groups
      R2281.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2281.weights by decide +kernel]
        exact R2281.endpoints_ok) (sorted_of_strict _ R2281.strict)

theorem row2282 : RowHistogram (V2K14MovingAffine17.part13[2]) := by
  let r := V2K14MovingAffine17.part13[2]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2282.groups R2282.strict
  · rw [show r.sourceIndex = 2326 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2282.tape R2282.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2282.groups
      R2282.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2282.weights by decide +kernel]
        exact R2282.endpoints_ok) (sorted_of_strict _ R2282.strict)

theorem row2283 : RowHistogram (V2K14MovingAffine17.part13[3]) := by
  let r := V2K14MovingAffine17.part13[3]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2283.groups R2283.strict
  · rw [show r.sourceIndex = 2327 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2283.tape R2283.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2283.groups
      R2283.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2283.weights by decide +kernel]
        exact R2283.endpoints_ok) (sorted_of_strict _ R2283.strict)

theorem row2284 : RowHistogram (V2K14MovingAffine17.part13[4]) := by
  let r := V2K14MovingAffine17.part13[4]
  let s := (LargeSpectra.data145.complete LargeSpectra.valid145 LargeSpectra.unique145)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2284.groups R2284.strict
  · rw [show r.sourceIndex = 2328 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2284.tape R2284.word (canonical_masks LargeSpectra.data145 LargeSpectra.valid145 LargeSpectra.unique145 LargeSpectra.Tape145.bits LargeSpectra.Tape145.valid) R2284.groups
      R2284.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2284.weights by decide +kernel]
        exact R2284.endpoints_ok) (sorted_of_strict _ R2284.strict)

theorem row2285 : RowHistogram (V2K14MovingAffine17.part13[5]) := by
  let r := V2K14MovingAffine17.part13[5]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2285.groups R2285.strict
  · rw [show r.sourceIndex = 2329 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2285.tape R2285.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2285.groups
      R2285.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2285.weights by decide +kernel]
        exact R2285.endpoints_ok) (sorted_of_strict _ R2285.strict)

theorem row2286 : RowHistogram (V2K14MovingAffine17.part13[6]) := by
  let r := V2K14MovingAffine17.part13[6]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2286.groups R2286.strict
  · rw [show r.sourceIndex = 2330 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2286.tape R2286.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2286.groups
      R2286.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2286.weights by decide +kernel]
        exact R2286.endpoints_ok) (sorted_of_strict _ R2286.strict)

theorem row2287 : RowHistogram (V2K14MovingAffine17.part13[7]) := by
  let r := V2K14MovingAffine17.part13[7]
  let s := (LargeSpectra.data118.complete LargeSpectra.valid118 LargeSpectra.unique118)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2287.groups R2287.strict
  · rw [show r.sourceIndex = 2331 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2287.tape R2287.word (canonical_masks LargeSpectra.data118 LargeSpectra.valid118 LargeSpectra.unique118 LargeSpectra.Tape118.bits LargeSpectra.Tape118.valid) R2287.groups
      R2287.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2287.weights by decide +kernel]
        exact R2287.endpoints_ok) (sorted_of_strict _ R2287.strict)

theorem V2K14GroupRows285_covered : ∀ r ∈ V2K14MovingAffine17.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2280
  · exact row2281
  · exact row2282
  · exact row2283
  · exact row2284
  · exact row2285
  · exact row2286
  · exact row2287

end DistinctCycleLengths.V2K14Moving.GroupChecks
