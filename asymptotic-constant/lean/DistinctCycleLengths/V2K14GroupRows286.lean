module
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2288
public import DistinctCycleLengths.V2K14LargeTape176
public import DistinctCycleLengths.V2K14GroupEvidence2289
public import DistinctCycleLengths.V2K14LargeTape178
public import DistinctCycleLengths.V2K14GroupEvidence2290
public import DistinctCycleLengths.V2K14LargeTape180
public import DistinctCycleLengths.V2K14GroupEvidence2291
public import DistinctCycleLengths.V2K14LargeTape179
public import DistinctCycleLengths.V2K14GroupEvidence2292
public import DistinctCycleLengths.V2K14MidShape067
public import DistinctCycleLengths.V2K14GroupEvidence2293
public import DistinctCycleLengths.V2K14LargeTape056
public import DistinctCycleLengths.V2K14GroupEvidence2294
public import DistinctCycleLengths.V2K14LargeTape318
public import DistinctCycleLengths.V2K14GroupEvidence2295
public import DistinctCycleLengths.V2K14MidShape088

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2288 : RowHistogram (V2K14MovingAffine17.part14[0]) := by
  let r := V2K14MovingAffine17.part14[0]
  let s := (LargeSpectra.data176.complete LargeSpectra.valid176 LargeSpectra.unique176)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2288.groups R2288.strict
  · rw [show r.sourceIndex = 2332 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2288.tape R2288.word (canonical_masks LargeSpectra.data176 LargeSpectra.valid176 LargeSpectra.unique176 LargeSpectra.Tape176.bits LargeSpectra.Tape176.valid) R2288.groups
      R2288.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2288.weights by decide +kernel]
        exact R2288.endpoints_ok) (sorted_of_strict _ R2288.strict)

theorem row2289 : RowHistogram (V2K14MovingAffine17.part14[1]) := by
  let r := V2K14MovingAffine17.part14[1]
  let s := (LargeSpectra.data178.complete LargeSpectra.valid178 LargeSpectra.unique178)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2289.groups R2289.strict
  · rw [show r.sourceIndex = 2333 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2289.tape R2289.word (canonical_masks LargeSpectra.data178 LargeSpectra.valid178 LargeSpectra.unique178 LargeSpectra.Tape178.bits LargeSpectra.Tape178.valid) R2289.groups
      R2289.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2289.weights by decide +kernel]
        exact R2289.endpoints_ok) (sorted_of_strict _ R2289.strict)

theorem row2290 : RowHistogram (V2K14MovingAffine17.part14[2]) := by
  let r := V2K14MovingAffine17.part14[2]
  let s := (LargeSpectra.data180.complete LargeSpectra.valid180 LargeSpectra.unique180)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2290.groups R2290.strict
  · rw [show r.sourceIndex = 2334 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2290.tape R2290.word (canonical_masks LargeSpectra.data180 LargeSpectra.valid180 LargeSpectra.unique180 LargeSpectra.Tape180.bits LargeSpectra.Tape180.valid) R2290.groups
      R2290.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2290.weights by decide +kernel]
        exact R2290.endpoints_ok) (sorted_of_strict _ R2290.strict)

theorem row2291 : RowHistogram (V2K14MovingAffine17.part14[3]) := by
  let r := V2K14MovingAffine17.part14[3]
  let s := (LargeSpectra.data179.complete LargeSpectra.valid179 LargeSpectra.unique179)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2291.groups R2291.strict
  · rw [show r.sourceIndex = 2335 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2291.tape R2291.word (canonical_masks LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2291.groups
      R2291.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2291.weights by decide +kernel]
        exact R2291.endpoints_ok) (sorted_of_strict _ R2291.strict)

theorem row2292 : RowHistogram (V2K14MovingAffine17.part14[4]) := by
  let r := V2K14MovingAffine17.part14[4]
  let s := MidSpectra.shape67
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2292.groups R2292.strict
  · rw [show r.sourceIndex = 2336 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2292.tape R2292.word (explicit_masks _) R2292.groups
      R2292.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2292.weights by decide +kernel]
        exact R2292.endpoints_ok) (sorted_of_strict _ R2292.strict)

theorem row2293 : RowHistogram (V2K14MovingAffine17.part14[5]) := by
  let r := V2K14MovingAffine17.part14[5]
  let s := (LargeSpectra.data56.complete LargeSpectra.valid56 LargeSpectra.unique56)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2293.groups R2293.strict
  · rw [show r.sourceIndex = 2337 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2293.tape R2293.word (canonical_masks LargeSpectra.data56 LargeSpectra.valid56 LargeSpectra.unique56 LargeSpectra.Tape056.bits LargeSpectra.Tape056.valid) R2293.groups
      R2293.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2293.weights by decide +kernel]
        exact R2293.endpoints_ok) (sorted_of_strict _ R2293.strict)

theorem row2294 : RowHistogram (V2K14MovingAffine17.part14[6]) := by
  let r := V2K14MovingAffine17.part14[6]
  let s := (LargeSpectra.data318.complete LargeSpectra.valid318 LargeSpectra.unique318)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2294.groups R2294.strict
  · rw [show r.sourceIndex = 2338 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2294.tape R2294.word (canonical_masks LargeSpectra.data318 LargeSpectra.valid318 LargeSpectra.unique318 LargeSpectra.Tape318.bits LargeSpectra.Tape318.valid) R2294.groups
      R2294.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R2294.weights by decide +kernel]
        exact R2294.endpoints_ok) (sorted_of_strict _ R2294.strict)

theorem row2295 : RowHistogram (V2K14MovingAffine17.part14[7]) := by
  let r := V2K14MovingAffine17.part14[7]
  let s := MidSpectra.shape88
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2295.groups R2295.strict
  · rw [show r.sourceIndex = 2339 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 204 R2295.tape R2295.word (explicit_masks _) R2295.groups
      R2295.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2295.weights by decide +kernel]
        exact R2295.endpoints_ok) (sorted_of_strict _ R2295.strict)

theorem V2K14GroupRows286_covered : ∀ r ∈ V2K14MovingAffine17.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2288
  · exact row2289
  · exact row2290
  · exact row2291
  · exact row2292
  · exact row2293
  · exact row2294
  · exact row2295

end DistinctCycleLengths.V2K14Moving.GroupChecks
