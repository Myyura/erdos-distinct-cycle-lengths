module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2792
public import DistinctCycleLengths.V2K14LargeTape368
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2792

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2792 : RowHistogram (V2K14MovingAffine21.part13[0]) := by
  let r := V2K14MovingAffine21.part13[0]
  let s := (LargeSpectra.data368.fromTape LargeSpectra.valid368 LargeSpectra.unique368 LargeSpectra.Tape368.bits LargeSpectra.Tape368.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data368.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2792.groups R2792.strict
  · rw [show r.sourceIndex = 2836 by decide +kernel]
    exact R2792.catalogue_report
  · exact physical_grouped r s.data.masks 16384 R2792.tape R2792.word (masks_on_tape LargeSpectra.data368 LargeSpectra.valid368 LargeSpectra.unique368 LargeSpectra.Tape368.bits LargeSpectra.Tape368.valid) R2792.groups
      R2792.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2792.weights by decide +kernel]
        exact R2792.endpoints_ok) (sorted_of_strict _ R2792.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
