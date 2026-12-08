module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2802
public import DistinctCycleLengths.V2K14LargeTape358
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2802

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2802 : RowHistogram (V2K14MovingAffine21.part14[2]) := by
  let r := V2K14MovingAffine21.part14[2]
  let s := (LargeSpectra.data358.fromTape LargeSpectra.valid358 LargeSpectra.unique358 LargeSpectra.Tape358.bits LargeSpectra.Tape358.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data358.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2802.groups R2802.strict
  · rw [show r.sourceIndex = 2846 by decide +kernel]
    exact R2802.catalogue_report
  · exact physical_grouped r s.data.masks 8192 R2802.tape R2802.word (masks_on_tape LargeSpectra.data358 LargeSpectra.valid358 LargeSpectra.unique358 LargeSpectra.Tape358.bits LargeSpectra.Tape358.valid) R2802.groups
      R2802.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2802.weights by decide +kernel]
        exact R2802.endpoints_ok) (sorted_of_strict _ R2802.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
