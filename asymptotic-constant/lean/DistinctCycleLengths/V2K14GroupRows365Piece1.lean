module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2924
public import DistinctCycleLengths.V2K14LargeTape275
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2924
public import DistinctCycleLengths.V2K14GroupEvidence2925
public import DistinctCycleLengths.V2K14LargeTape307
public import DistinctCycleLengths.V2K14GroupReport2925
public import DistinctCycleLengths.V2K14GroupEvidence2926
public import DistinctCycleLengths.V2K14LargeTape064
public import DistinctCycleLengths.V2K14GroupEvidence2927
public import DistinctCycleLengths.V2K14LargeTape028

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2924 : RowHistogram (V2K14MovingAffine22.part13[4]) := by
  let r := V2K14MovingAffine22.part13[4]
  let s := (LargeSpectra.data275.fromTape LargeSpectra.valid275 LargeSpectra.unique275 LargeSpectra.Tape275.bits LargeSpectra.Tape275.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data275.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2924.groups R2924.strict
  · rw [show r.sourceIndex = 2968 by decide +kernel]
    exact R2924.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2924.tape R2924.word (masks_on_tape LargeSpectra.data275 LargeSpectra.valid275 LargeSpectra.unique275 LargeSpectra.Tape275.bits LargeSpectra.Tape275.valid) R2924.groups
      R2924.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2924.weights by decide +kernel]
        exact R2924.endpoints_ok) (sorted_of_strict _ R2924.strict)

theorem row2925 : RowHistogram (V2K14MovingAffine22.part13[5]) := by
  let r := V2K14MovingAffine22.part13[5]
  let s := (LargeSpectra.data307.fromTape LargeSpectra.valid307 LargeSpectra.unique307 LargeSpectra.Tape307.bits LargeSpectra.Tape307.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data307.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2925.groups R2925.strict
  · rw [show r.sourceIndex = 2969 by decide +kernel]
    exact R2925.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2925.tape R2925.word (masks_on_tape LargeSpectra.data307 LargeSpectra.valid307 LargeSpectra.unique307 LargeSpectra.Tape307.bits LargeSpectra.Tape307.valid) R2925.groups
      R2925.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2925.weights by decide +kernel]
        exact R2925.endpoints_ok) (sorted_of_strict _ R2925.strict)

theorem row2926 : RowHistogram (V2K14MovingAffine22.part13[6]) := by
  let r := V2K14MovingAffine22.part13[6]
  let s := (LargeSpectra.data64.fromTape LargeSpectra.valid64 LargeSpectra.unique64 LargeSpectra.Tape064.bits LargeSpectra.Tape064.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data64.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2926.groups R2926.strict
  · rw [show r.sourceIndex = 2970 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2926.tape R2926.word (masks_on_tape LargeSpectra.data64 LargeSpectra.valid64 LargeSpectra.unique64 LargeSpectra.Tape064.bits LargeSpectra.Tape064.valid) R2926.groups
      R2926.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2926.weights by decide +kernel]
        exact R2926.endpoints_ok) (sorted_of_strict _ R2926.strict)

theorem row2927 : RowHistogram (V2K14MovingAffine22.part13[7]) := by
  let r := V2K14MovingAffine22.part13[7]
  let s := (LargeSpectra.data28.fromTape LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data28.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2927.groups R2927.strict
  · rw [show r.sourceIndex = 2971 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2927.tape R2927.word (masks_on_tape LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R2927.groups
      R2927.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2927.weights by decide +kernel]
        exact R2927.endpoints_ok) (sorted_of_strict _ R2927.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
