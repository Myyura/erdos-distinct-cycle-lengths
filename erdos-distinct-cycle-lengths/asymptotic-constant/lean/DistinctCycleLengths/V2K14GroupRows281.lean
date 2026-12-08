module
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2248
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence2249
public import DistinctCycleLengths.V2K14LargeTape320
public import DistinctCycleLengths.V2K14GroupEvidence2250
public import DistinctCycleLengths.V2K14MidShape093
public import DistinctCycleLengths.V2K14GroupEvidence2251
public import DistinctCycleLengths.V2K14MidShape110
public import DistinctCycleLengths.V2K14GroupEvidence2252
public import DistinctCycleLengths.V2K14GroupEvidence2253
public import DistinctCycleLengths.V2K14LargeTape328
public import DistinctCycleLengths.V2K14GroupEvidence2254
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence2255

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2248 : RowHistogram (V2K14MovingAffine17.part9[0]) := by
  let r := V2K14MovingAffine17.part9[0]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2248.groups R2248.strict
  · rw [show r.sourceIndex = 2292 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2248.tape R2248.word (explicit_masks _) R2248.groups
      R2248.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2248.weights by decide +kernel]
        exact R2248.endpoints_ok) (sorted_of_strict _ R2248.strict)

theorem row2249 : RowHistogram (V2K14MovingAffine17.part9[1]) := by
  let r := V2K14MovingAffine17.part9[1]
  let s := (LargeSpectra.data320.complete LargeSpectra.valid320 LargeSpectra.unique320)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2249.groups R2249.strict
  · rw [show r.sourceIndex = 2293 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2249.tape R2249.word (canonical_masks LargeSpectra.data320 LargeSpectra.valid320 LargeSpectra.unique320 LargeSpectra.Tape320.bits LargeSpectra.Tape320.valid) R2249.groups
      R2249.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2249.weights by decide +kernel]
        exact R2249.endpoints_ok) (sorted_of_strict _ R2249.strict)

theorem row2250 : RowHistogram (V2K14MovingAffine17.part9[2]) := by
  let r := V2K14MovingAffine17.part9[2]
  let s := MidSpectra.shape93
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2250.groups R2250.strict
  · rw [show r.sourceIndex = 2294 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 200 R2250.tape R2250.word (explicit_masks _) R2250.groups
      R2250.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2250.weights by decide +kernel]
        exact R2250.endpoints_ok) (sorted_of_strict _ R2250.strict)

theorem row2251 : RowHistogram (V2K14MovingAffine17.part9[3]) := by
  let r := V2K14MovingAffine17.part9[3]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2251.groups R2251.strict
  · rw [show r.sourceIndex = 2295 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R2251.tape R2251.word (explicit_masks _) R2251.groups
      R2251.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2251.weights by decide +kernel]
        exact R2251.endpoints_ok) (sorted_of_strict _ R2251.strict)

theorem row2252 : RowHistogram (V2K14MovingAffine17.part9[4]) := by
  let r := V2K14MovingAffine17.part9[4]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2252.groups R2252.strict
  · rw [show r.sourceIndex = 2296 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R2252.tape R2252.word (explicit_masks _) R2252.groups
      R2252.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2252.weights by decide +kernel]
        exact R2252.endpoints_ok) (sorted_of_strict _ R2252.strict)

theorem row2253 : RowHistogram (V2K14MovingAffine17.part9[5]) := by
  let r := V2K14MovingAffine17.part9[5]
  let s := (LargeSpectra.data328.complete LargeSpectra.valid328 LargeSpectra.unique328)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2253.groups R2253.strict
  · rw [show r.sourceIndex = 2297 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2253.tape R2253.word (canonical_masks LargeSpectra.data328 LargeSpectra.valid328 LargeSpectra.unique328 LargeSpectra.Tape328.bits LargeSpectra.Tape328.valid) R2253.groups
      R2253.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2253.weights by decide +kernel]
        exact R2253.endpoints_ok) (sorted_of_strict _ R2253.strict)

theorem row2254 : RowHistogram (V2K14MovingAffine17.part9[6]) := by
  let r := V2K14MovingAffine17.part9[6]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2254.groups R2254.strict
  · rw [show r.sourceIndex = 2298 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2254.tape R2254.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2254.groups
      R2254.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2254.weights by decide +kernel]
        exact R2254.endpoints_ok) (sorted_of_strict _ R2254.strict)

theorem row2255 : RowHistogram (V2K14MovingAffine17.part9[7]) := by
  let r := V2K14MovingAffine17.part9[7]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2255.groups R2255.strict
  · rw [show r.sourceIndex = 2299 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2255.tape R2255.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2255.groups
      R2255.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2255.weights by decide +kernel]
        exact R2255.endpoints_ok) (sorted_of_strict _ R2255.strict)

theorem V2K14GroupRows281_covered : ∀ r ∈ V2K14MovingAffine17.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2248
  · exact row2249
  · exact row2250
  · exact row2251
  · exact row2252
  · exact row2253
  · exact row2254
  · exact row2255

end DistinctCycleLengths.V2K14Moving.GroupChecks
