module
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2376
public import DistinctCycleLengths.V2K14LargeTape084
public import DistinctCycleLengths.V2K14GroupEvidence2377
public import DistinctCycleLengths.V2K14LargeTape289
public import DistinctCycleLengths.V2K14GroupEvidence2378
public import DistinctCycleLengths.V2K14LargeTape227
public import DistinctCycleLengths.V2K14GroupEvidence2379
public import DistinctCycleLengths.V2K14LargeTape016
public import DistinctCycleLengths.V2K14GroupEvidence2380
public import DistinctCycleLengths.V2K14LargeTape265
public import DistinctCycleLengths.V2K14GroupEvidence2381
public import DistinctCycleLengths.V2K14LargeTape310
public import DistinctCycleLengths.V2K14GroupEvidence2382
public import DistinctCycleLengths.V2K14LargeTape099
public import DistinctCycleLengths.V2K14GroupEvidence2383
public import DistinctCycleLengths.V2K14LargeTape295

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2376 : RowHistogram (V2K14MovingAffine18.part9[0]) := by
  let r := V2K14MovingAffine18.part9[0]
  let s := (LargeSpectra.data84.complete LargeSpectra.valid84 LargeSpectra.unique84)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2376.groups R2376.strict
  · rw [show r.sourceIndex = 2420 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2376.tape R2376.word (canonical_masks LargeSpectra.data84 LargeSpectra.valid84 LargeSpectra.unique84 LargeSpectra.Tape084.bits LargeSpectra.Tape084.valid) R2376.groups
      R2376.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2376.weights by decide +kernel]
        exact R2376.endpoints_ok) (sorted_of_strict _ R2376.strict)

theorem row2377 : RowHistogram (V2K14MovingAffine18.part9[1]) := by
  let r := V2K14MovingAffine18.part9[1]
  let s := (LargeSpectra.data289.complete LargeSpectra.valid289 LargeSpectra.unique289)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2377.groups R2377.strict
  · rw [show r.sourceIndex = 2421 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2377.tape R2377.word (canonical_masks LargeSpectra.data289 LargeSpectra.valid289 LargeSpectra.unique289 LargeSpectra.Tape289.bits LargeSpectra.Tape289.valid) R2377.groups
      R2377.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2377.weights by decide +kernel]
        exact R2377.endpoints_ok) (sorted_of_strict _ R2377.strict)

theorem row2378 : RowHistogram (V2K14MovingAffine18.part9[2]) := by
  let r := V2K14MovingAffine18.part9[2]
  let s := (LargeSpectra.data227.complete LargeSpectra.valid227 LargeSpectra.unique227)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2378.groups R2378.strict
  · rw [show r.sourceIndex = 2422 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2378.tape R2378.word (canonical_masks LargeSpectra.data227 LargeSpectra.valid227 LargeSpectra.unique227 LargeSpectra.Tape227.bits LargeSpectra.Tape227.valid) R2378.groups
      R2378.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2378.weights by decide +kernel]
        exact R2378.endpoints_ok) (sorted_of_strict _ R2378.strict)

theorem row2379 : RowHistogram (V2K14MovingAffine18.part9[3]) := by
  let r := V2K14MovingAffine18.part9[3]
  let s := (LargeSpectra.data16.complete LargeSpectra.valid16 LargeSpectra.unique16)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2379.groups R2379.strict
  · rw [show r.sourceIndex = 2423 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2379.tape R2379.word (canonical_masks LargeSpectra.data16 LargeSpectra.valid16 LargeSpectra.unique16 LargeSpectra.Tape016.bits LargeSpectra.Tape016.valid) R2379.groups
      R2379.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2379.weights by decide +kernel]
        exact R2379.endpoints_ok) (sorted_of_strict _ R2379.strict)

theorem row2380 : RowHistogram (V2K14MovingAffine18.part9[4]) := by
  let r := V2K14MovingAffine18.part9[4]
  let s := (LargeSpectra.data265.complete LargeSpectra.valid265 LargeSpectra.unique265)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2380.groups R2380.strict
  · rw [show r.sourceIndex = 2424 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2380.tape R2380.word (canonical_masks LargeSpectra.data265 LargeSpectra.valid265 LargeSpectra.unique265 LargeSpectra.Tape265.bits LargeSpectra.Tape265.valid) R2380.groups
      R2380.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2380.weights by decide +kernel]
        exact R2380.endpoints_ok) (sorted_of_strict _ R2380.strict)

theorem row2381 : RowHistogram (V2K14MovingAffine18.part9[5]) := by
  let r := V2K14MovingAffine18.part9[5]
  let s := (LargeSpectra.data310.complete LargeSpectra.valid310 LargeSpectra.unique310)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2381.groups R2381.strict
  · rw [show r.sourceIndex = 2425 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2381.tape R2381.word (canonical_masks LargeSpectra.data310 LargeSpectra.valid310 LargeSpectra.unique310 LargeSpectra.Tape310.bits LargeSpectra.Tape310.valid) R2381.groups
      R2381.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2381.weights by decide +kernel]
        exact R2381.endpoints_ok) (sorted_of_strict _ R2381.strict)

theorem row2382 : RowHistogram (V2K14MovingAffine18.part9[6]) := by
  let r := V2K14MovingAffine18.part9[6]
  let s := (LargeSpectra.data99.complete LargeSpectra.valid99 LargeSpectra.unique99)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2382.groups R2382.strict
  · rw [show r.sourceIndex = 2426 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2382.tape R2382.word (canonical_masks LargeSpectra.data99 LargeSpectra.valid99 LargeSpectra.unique99 LargeSpectra.Tape099.bits LargeSpectra.Tape099.valid) R2382.groups
      R2382.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2382.weights by decide +kernel]
        exact R2382.endpoints_ok) (sorted_of_strict _ R2382.strict)

theorem row2383 : RowHistogram (V2K14MovingAffine18.part9[7]) := by
  let r := V2K14MovingAffine18.part9[7]
  let s := (LargeSpectra.data295.complete LargeSpectra.valid295 LargeSpectra.unique295)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2383.groups R2383.strict
  · rw [show r.sourceIndex = 2427 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2383.tape R2383.word (canonical_masks LargeSpectra.data295 LargeSpectra.valid295 LargeSpectra.unique295 LargeSpectra.Tape295.bits LargeSpectra.Tape295.valid) R2383.groups
      R2383.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2383.weights by decide +kernel]
        exact R2383.endpoints_ok) (sorted_of_strict _ R2383.strict)

theorem V2K14GroupRows297_covered : ∀ r ∈ V2K14MovingAffine18.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2376
  · exact row2377
  · exact row2378
  · exact row2379
  · exact row2380
  · exact row2381
  · exact row2382
  · exact row2383

end DistinctCycleLengths.V2K14Moving.GroupChecks
