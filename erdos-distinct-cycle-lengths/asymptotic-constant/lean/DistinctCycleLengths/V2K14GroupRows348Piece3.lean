module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2787
public import DistinctCycleLengths.V2K14LargeTape213
public import DistinctCycleLengths.V2BandMarkedTape

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2787 : RowHistogram (V2K14MovingAffine21.part12[3]) := by
  let r := V2K14MovingAffine21.part12[3]
  let s := (LargeSpectra.data213.fromTape LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data213.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2787.groups R2787.strict
  · rw [show r.sourceIndex = 2831 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2787.tape R2787.word (masks_on_tape LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R2787.groups
      R2787.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2787.weights by decide +kernel]
        exact R2787.endpoints_ok) (sorted_of_strict _ R2787.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
