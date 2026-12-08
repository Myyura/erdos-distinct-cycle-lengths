module
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2296
public import DistinctCycleLengths.V2K14LargeTape038
public import DistinctCycleLengths.V2K14GroupEvidence2297
public import DistinctCycleLengths.V2K14MidShape017
public import DistinctCycleLengths.V2K14GroupEvidence2298
public import DistinctCycleLengths.V2K14MidShape128
public import DistinctCycleLengths.V2K14GroupEvidence2299
public import DistinctCycleLengths.V2K14LargeTape069
public import DistinctCycleLengths.V2K14GroupEvidence2300
public import DistinctCycleLengths.V2K14LargeTape067
public import DistinctCycleLengths.V2K14GroupEvidence2301
public import DistinctCycleLengths.V2K14LargeTape056
public import DistinctCycleLengths.V2K14GroupEvidence2302
public import DistinctCycleLengths.V2K14LargeTape310
public import DistinctCycleLengths.V2K14GroupEvidence2303
public import DistinctCycleLengths.V2K14LargeTape273

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2296 : RowHistogram (V2K14MovingAffine17.part15[0]) := by
  let r := V2K14MovingAffine17.part15[0]
  let s := (LargeSpectra.data38.complete LargeSpectra.valid38 LargeSpectra.unique38)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2296.groups R2296.strict
  · rw [show r.sourceIndex = 2340 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2296.tape R2296.word (canonical_masks LargeSpectra.data38 LargeSpectra.valid38 LargeSpectra.unique38 LargeSpectra.Tape038.bits LargeSpectra.Tape038.valid) R2296.groups
      R2296.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R2296.weights by decide +kernel]
        exact R2296.endpoints_ok) (sorted_of_strict _ R2296.strict)

theorem row2297 : RowHistogram (V2K14MovingAffine17.part15[1]) := by
  let r := V2K14MovingAffine17.part15[1]
  let s := MidSpectra.shape17
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2297.groups R2297.strict
  · rw [show r.sourceIndex = 2341 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2297.tape R2297.word (explicit_masks _) R2297.groups
      R2297.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2297.weights by decide +kernel]
        exact R2297.endpoints_ok) (sorted_of_strict _ R2297.strict)

theorem row2298 : RowHistogram (V2K14MovingAffine17.part15[2]) := by
  let r := V2K14MovingAffine17.part15[2]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2298.groups R2298.strict
  · rw [show r.sourceIndex = 2342 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2298.tape R2298.word (explicit_masks _) R2298.groups
      R2298.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2298.weights by decide +kernel]
        exact R2298.endpoints_ok) (sorted_of_strict _ R2298.strict)

theorem row2299 : RowHistogram (V2K14MovingAffine17.part15[3]) := by
  let r := V2K14MovingAffine17.part15[3]
  let s := (LargeSpectra.data69.complete LargeSpectra.valid69 LargeSpectra.unique69)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2299.groups R2299.strict
  · rw [show r.sourceIndex = 2343 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2299.tape R2299.word (canonical_masks LargeSpectra.data69 LargeSpectra.valid69 LargeSpectra.unique69 LargeSpectra.Tape069.bits LargeSpectra.Tape069.valid) R2299.groups
      R2299.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2299.weights by decide +kernel]
        exact R2299.endpoints_ok) (sorted_of_strict _ R2299.strict)

theorem row2300 : RowHistogram (V2K14MovingAffine17.part15[4]) := by
  let r := V2K14MovingAffine17.part15[4]
  let s := (LargeSpectra.data67.complete LargeSpectra.valid67 LargeSpectra.unique67)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2300.groups R2300.strict
  · rw [show r.sourceIndex = 2344 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2300.tape R2300.word (canonical_masks LargeSpectra.data67 LargeSpectra.valid67 LargeSpectra.unique67 LargeSpectra.Tape067.bits LargeSpectra.Tape067.valid) R2300.groups
      R2300.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2300.weights by decide +kernel]
        exact R2300.endpoints_ok) (sorted_of_strict _ R2300.strict)

theorem row2301 : RowHistogram (V2K14MovingAffine17.part15[5]) := by
  let r := V2K14MovingAffine17.part15[5]
  let s := (LargeSpectra.data56.complete LargeSpectra.valid56 LargeSpectra.unique56)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2301.groups R2301.strict
  · rw [show r.sourceIndex = 2345 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2301.tape R2301.word (canonical_masks LargeSpectra.data56 LargeSpectra.valid56 LargeSpectra.unique56 LargeSpectra.Tape056.bits LargeSpectra.Tape056.valid) R2301.groups
      R2301.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2301.weights by decide +kernel]
        exact R2301.endpoints_ok) (sorted_of_strict _ R2301.strict)

theorem row2302 : RowHistogram (V2K14MovingAffine17.part15[6]) := by
  let r := V2K14MovingAffine17.part15[6]
  let s := (LargeSpectra.data310.complete LargeSpectra.valid310 LargeSpectra.unique310)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2302.groups R2302.strict
  · rw [show r.sourceIndex = 2346 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2302.tape R2302.word (canonical_masks LargeSpectra.data310 LargeSpectra.valid310 LargeSpectra.unique310 LargeSpectra.Tape310.bits LargeSpectra.Tape310.valid) R2302.groups
      R2302.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2302.weights by decide +kernel]
        exact R2302.endpoints_ok) (sorted_of_strict _ R2302.strict)

theorem row2303 : RowHistogram (V2K14MovingAffine17.part15[7]) := by
  let r := V2K14MovingAffine17.part15[7]
  let s := (LargeSpectra.data273.complete LargeSpectra.valid273 LargeSpectra.unique273)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2303.groups R2303.strict
  · rw [show r.sourceIndex = 2347 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2303.tape R2303.word (canonical_masks LargeSpectra.data273 LargeSpectra.valid273 LargeSpectra.unique273 LargeSpectra.Tape273.bits LargeSpectra.Tape273.valid) R2303.groups
      R2303.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R2303.weights by decide +kernel]
        exact R2303.endpoints_ok) (sorted_of_strict _ R2303.strict)

theorem V2K14GroupRows287_covered : ∀ r ∈ V2K14MovingAffine17.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2296
  · exact row2297
  · exact row2298
  · exact row2299
  · exact row2300
  · exact row2301
  · exact row2302
  · exact row2303

end DistinctCycleLengths.V2K14Moving.GroupChecks
