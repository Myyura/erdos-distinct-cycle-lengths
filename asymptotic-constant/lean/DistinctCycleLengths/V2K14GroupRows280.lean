module
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2240
public import DistinctCycleLengths.V2K14MidShape054
public import DistinctCycleLengths.V2K14GroupEvidence2241
public import DistinctCycleLengths.V2K14MidShape041
public import DistinctCycleLengths.V2K14GroupEvidence2242
public import DistinctCycleLengths.V2K14LargeTape251
public import DistinctCycleLengths.V2K14GroupEvidence2243
public import DistinctCycleLengths.V2K14MidShape000
public import DistinctCycleLengths.V2K14GroupEvidence2244
public import DistinctCycleLengths.V2K14LargeTape328
public import DistinctCycleLengths.V2K14GroupEvidence2245
public import DistinctCycleLengths.V2K14GroupEvidence2246
public import DistinctCycleLengths.V2K14GroupEvidence2247
public import DistinctCycleLengths.V2K14LargeTape032

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2240 : RowHistogram (V2K14MovingAffine17.part8[0]) := by
  let r := V2K14MovingAffine17.part8[0]
  let s := MidSpectra.shape54
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2240.groups R2240.strict
  · rw [show r.sourceIndex = 2284 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 209 R2240.tape R2240.word (explicit_masks _) R2240.groups
      R2240.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2240.weights by decide +kernel]
        exact R2240.endpoints_ok) (sorted_of_strict _ R2240.strict)

theorem row2241 : RowHistogram (V2K14MovingAffine17.part8[1]) := by
  let r := V2K14MovingAffine17.part8[1]
  let s := MidSpectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2241.groups R2241.strict
  · rw [show r.sourceIndex = 2285 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2241.tape R2241.word (explicit_masks _) R2241.groups
      R2241.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2241.weights by decide +kernel]
        exact R2241.endpoints_ok) (sorted_of_strict _ R2241.strict)

theorem row2242 : RowHistogram (V2K14MovingAffine17.part8[2]) := by
  let r := V2K14MovingAffine17.part8[2]
  let s := (LargeSpectra.data251.complete LargeSpectra.valid251 LargeSpectra.unique251)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2242.groups R2242.strict
  · rw [show r.sourceIndex = 2286 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2242.tape R2242.word (canonical_masks LargeSpectra.data251 LargeSpectra.valid251 LargeSpectra.unique251 LargeSpectra.Tape251.bits LargeSpectra.Tape251.valid) R2242.groups
      R2242.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2242.weights by decide +kernel]
        exact R2242.endpoints_ok) (sorted_of_strict _ R2242.strict)

theorem row2243 : RowHistogram (V2K14MovingAffine17.part8[3]) := by
  let r := V2K14MovingAffine17.part8[3]
  let s := MidSpectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2243.groups R2243.strict
  · rw [show r.sourceIndex = 2287 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2243.tape R2243.word (explicit_masks _) R2243.groups
      R2243.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2243.weights by decide +kernel]
        exact R2243.endpoints_ok) (sorted_of_strict _ R2243.strict)

theorem row2244 : RowHistogram (V2K14MovingAffine17.part8[4]) := by
  let r := V2K14MovingAffine17.part8[4]
  let s := (LargeSpectra.data328.complete LargeSpectra.valid328 LargeSpectra.unique328)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2244.groups R2244.strict
  · rw [show r.sourceIndex = 2288 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2244.tape R2244.word (canonical_masks LargeSpectra.data328 LargeSpectra.valid328 LargeSpectra.unique328 LargeSpectra.Tape328.bits LargeSpectra.Tape328.valid) R2244.groups
      R2244.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2244.weights by decide +kernel]
        exact R2244.endpoints_ok) (sorted_of_strict _ R2244.strict)

theorem row2245 : RowHistogram (V2K14MovingAffine17.part8[5]) := by
  let r := V2K14MovingAffine17.part8[5]
  let s := (LargeSpectra.data328.complete LargeSpectra.valid328 LargeSpectra.unique328)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2245.groups R2245.strict
  · rw [show r.sourceIndex = 2289 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2245.tape R2245.word (canonical_masks LargeSpectra.data328 LargeSpectra.valid328 LargeSpectra.unique328 LargeSpectra.Tape328.bits LargeSpectra.Tape328.valid) R2245.groups
      R2245.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2245.weights by decide +kernel]
        exact R2245.endpoints_ok) (sorted_of_strict _ R2245.strict)

theorem row2246 : RowHistogram (V2K14MovingAffine17.part8[6]) := by
  let r := V2K14MovingAffine17.part8[6]
  let s := (LargeSpectra.data328.complete LargeSpectra.valid328 LargeSpectra.unique328)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2246.groups R2246.strict
  · rw [show r.sourceIndex = 2290 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2246.tape R2246.word (canonical_masks LargeSpectra.data328 LargeSpectra.valid328 LargeSpectra.unique328 LargeSpectra.Tape328.bits LargeSpectra.Tape328.valid) R2246.groups
      R2246.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2246.weights by decide +kernel]
        exact R2246.endpoints_ok) (sorted_of_strict _ R2246.strict)

theorem row2247 : RowHistogram (V2K14MovingAffine17.part8[7]) := by
  let r := V2K14MovingAffine17.part8[7]
  let s := (LargeSpectra.data32.complete LargeSpectra.valid32 LargeSpectra.unique32)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2247.groups R2247.strict
  · rw [show r.sourceIndex = 2291 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2247.tape R2247.word (canonical_masks LargeSpectra.data32 LargeSpectra.valid32 LargeSpectra.unique32 LargeSpectra.Tape032.bits LargeSpectra.Tape032.valid) R2247.groups
      R2247.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2247.weights by decide +kernel]
        exact R2247.endpoints_ok) (sorted_of_strict _ R2247.strict)

theorem V2K14GroupRows280_covered : ∀ r ∈ V2K14MovingAffine17.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2240
  · exact row2241
  · exact row2242
  · exact row2243
  · exact row2244
  · exact row2245
  · exact row2246
  · exact row2247

end DistinctCycleLengths.V2K14Moving.GroupChecks
