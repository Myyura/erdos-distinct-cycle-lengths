module
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2328
public import DistinctCycleLengths.V2K14LargeTape301
public import DistinctCycleLengths.V2K14GroupEvidence2329
public import DistinctCycleLengths.V2K14LargeTape149
public import DistinctCycleLengths.V2K14GroupEvidence2330
public import DistinctCycleLengths.V2K14MidShape064
public import DistinctCycleLengths.V2K14GroupEvidence2331
public import DistinctCycleLengths.V2K14LargeTape276
public import DistinctCycleLengths.V2K14GroupEvidence2332
public import DistinctCycleLengths.V2K14MidShape037
public import DistinctCycleLengths.V2K14GroupEvidence2333
public import DistinctCycleLengths.V2K14MidShape043
public import DistinctCycleLengths.V2K14GroupEvidence2334
public import DistinctCycleLengths.V2K14LargeTape209
public import DistinctCycleLengths.V2K14GroupEvidence2335
public import DistinctCycleLengths.V2K14LargeTape099

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2328 : RowHistogram (V2K14MovingAffine18.part3[0]) := by
  let r := V2K14MovingAffine18.part3[0]
  let s := (LargeSpectra.data301.complete LargeSpectra.valid301 LargeSpectra.unique301)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2328.groups R2328.strict
  · rw [show r.sourceIndex = 2372 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2328.tape R2328.word (canonical_masks LargeSpectra.data301 LargeSpectra.valid301 LargeSpectra.unique301 LargeSpectra.Tape301.bits LargeSpectra.Tape301.valid) R2328.groups
      R2328.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2328.weights by decide +kernel]
        exact R2328.endpoints_ok) (sorted_of_strict _ R2328.strict)

theorem row2329 : RowHistogram (V2K14MovingAffine18.part3[1]) := by
  let r := V2K14MovingAffine18.part3[1]
  let s := (LargeSpectra.data149.complete LargeSpectra.valid149 LargeSpectra.unique149)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2329.groups R2329.strict
  · rw [show r.sourceIndex = 2373 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2329.tape R2329.word (canonical_masks LargeSpectra.data149 LargeSpectra.valid149 LargeSpectra.unique149 LargeSpectra.Tape149.bits LargeSpectra.Tape149.valid) R2329.groups
      R2329.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2329.weights by decide +kernel]
        exact R2329.endpoints_ok) (sorted_of_strict _ R2329.strict)

theorem row2330 : RowHistogram (V2K14MovingAffine18.part3[2]) := by
  let r := V2K14MovingAffine18.part3[2]
  let s := MidSpectra.shape64
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2330.groups R2330.strict
  · rw [show r.sourceIndex = 2374 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 204 R2330.tape R2330.word (explicit_masks _) R2330.groups
      R2330.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2330.weights by decide +kernel]
        exact R2330.endpoints_ok) (sorted_of_strict _ R2330.strict)

theorem row2331 : RowHistogram (V2K14MovingAffine18.part3[3]) := by
  let r := V2K14MovingAffine18.part3[3]
  let s := (LargeSpectra.data276.complete LargeSpectra.valid276 LargeSpectra.unique276)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2331.groups R2331.strict
  · rw [show r.sourceIndex = 2375 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2331.tape R2331.word (canonical_masks LargeSpectra.data276 LargeSpectra.valid276 LargeSpectra.unique276 LargeSpectra.Tape276.bits LargeSpectra.Tape276.valid) R2331.groups
      R2331.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2331.weights by decide +kernel]
        exact R2331.endpoints_ok) (sorted_of_strict _ R2331.strict)

theorem row2332 : RowHistogram (V2K14MovingAffine18.part3[4]) := by
  let r := V2K14MovingAffine18.part3[4]
  let s := MidSpectra.shape37
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2332.groups R2332.strict
  · rw [show r.sourceIndex = 2376 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2332.tape R2332.word (explicit_masks _) R2332.groups
      R2332.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2332.weights by decide +kernel]
        exact R2332.endpoints_ok) (sorted_of_strict _ R2332.strict)

theorem row2333 : RowHistogram (V2K14MovingAffine18.part3[5]) := by
  let r := V2K14MovingAffine18.part3[5]
  let s := MidSpectra.shape43
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2333.groups R2333.strict
  · rw [show r.sourceIndex = 2377 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2333.tape R2333.word (explicit_masks _) R2333.groups
      R2333.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2333.weights by decide +kernel]
        exact R2333.endpoints_ok) (sorted_of_strict _ R2333.strict)

theorem row2334 : RowHistogram (V2K14MovingAffine18.part3[6]) := by
  let r := V2K14MovingAffine18.part3[6]
  let s := (LargeSpectra.data209.complete LargeSpectra.valid209 LargeSpectra.unique209)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2334.groups R2334.strict
  · rw [show r.sourceIndex = 2378 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2334.tape R2334.word (canonical_masks LargeSpectra.data209 LargeSpectra.valid209 LargeSpectra.unique209 LargeSpectra.Tape209.bits LargeSpectra.Tape209.valid) R2334.groups
      R2334.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2334.weights by decide +kernel]
        exact R2334.endpoints_ok) (sorted_of_strict _ R2334.strict)

theorem row2335 : RowHistogram (V2K14MovingAffine18.part3[7]) := by
  let r := V2K14MovingAffine18.part3[7]
  let s := (LargeSpectra.data99.complete LargeSpectra.valid99 LargeSpectra.unique99)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2335.groups R2335.strict
  · rw [show r.sourceIndex = 2379 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2335.tape R2335.word (canonical_masks LargeSpectra.data99 LargeSpectra.valid99 LargeSpectra.unique99 LargeSpectra.Tape099.bits LargeSpectra.Tape099.valid) R2335.groups
      R2335.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2335.weights by decide +kernel]
        exact R2335.endpoints_ok) (sorted_of_strict _ R2335.strict)

theorem V2K14GroupRows291_covered : ∀ r ∈ V2K14MovingAffine18.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2328
  · exact row2329
  · exact row2330
  · exact row2331
  · exact row2332
  · exact row2333
  · exact row2334
  · exact row2335

end DistinctCycleLengths.V2K14Moving.GroupChecks
