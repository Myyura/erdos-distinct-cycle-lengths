module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2803
public import DistinctCycleLengths.V2K14LargeTape323
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2803

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2803 : RowHistogram (V2K14MovingAffine21.part14[3]) := by
  let r := V2K14MovingAffine21.part14[3]
  let s := (LargeSpectra.data323.fromTape LargeSpectra.valid323 LargeSpectra.unique323 LargeSpectra.Tape323.bits LargeSpectra.Tape323.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data323.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2803.groups R2803.strict
  · rw [show r.sourceIndex = 2847 by decide +kernel]
    exact R2803.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2803.tape R2803.word (masks_on_tape LargeSpectra.data323 LargeSpectra.valid323 LargeSpectra.unique323 LargeSpectra.Tape323.bits LargeSpectra.Tape323.valid) R2803.groups
      R2803.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2803.weights by decide +kernel]
        exact R2803.endpoints_ok) (sorted_of_strict _ R2803.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
