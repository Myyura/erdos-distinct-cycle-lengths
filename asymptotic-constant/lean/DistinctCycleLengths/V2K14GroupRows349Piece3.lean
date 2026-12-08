module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2795
public import DistinctCycleLengths.V2K14LargeTape351
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2795

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2795 : RowHistogram (V2K14MovingAffine21.part13[3]) := by
  let r := V2K14MovingAffine21.part13[3]
  let s := (LargeSpectra.data351.fromTape LargeSpectra.valid351 LargeSpectra.unique351 LargeSpectra.Tape351.bits LargeSpectra.Tape351.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data351.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2795.groups R2795.strict
  · rw [show r.sourceIndex = 2839 by decide +kernel]
    exact R2795.catalogue_report
  · exact physical_grouped r s.data.masks 8192 R2795.tape R2795.word (masks_on_tape LargeSpectra.data351 LargeSpectra.valid351 LargeSpectra.unique351 LargeSpectra.Tape351.bits LargeSpectra.Tape351.valid) R2795.groups
      R2795.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2795.weights by decide +kernel]
        exact R2795.endpoints_ok) (sorted_of_strict _ R2795.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
