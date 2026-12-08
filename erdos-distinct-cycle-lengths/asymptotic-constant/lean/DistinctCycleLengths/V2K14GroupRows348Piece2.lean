module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2786
public import DistinctCycleLengths.V2K14LargeTape381
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2786

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2786 : RowHistogram (V2K14MovingAffine21.part12[2]) := by
  let r := V2K14MovingAffine21.part12[2]
  let s := (LargeSpectra.data381.fromTape LargeSpectra.valid381 LargeSpectra.unique381 LargeSpectra.Tape381.bits LargeSpectra.Tape381.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data381.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2786.groups R2786.strict
  · rw [show r.sourceIndex = 2830 by decide +kernel]
    exact R2786.catalogue_report
  · exact physical_grouped r s.data.masks 16384 R2786.tape R2786.word (masks_on_tape LargeSpectra.data381 LargeSpectra.valid381 LargeSpectra.unique381 LargeSpectra.Tape381.bits LargeSpectra.Tape381.valid) R2786.groups
      R2786.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2786.weights by decide +kernel]
        exact R2786.endpoints_ok) (sorted_of_strict _ R2786.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
