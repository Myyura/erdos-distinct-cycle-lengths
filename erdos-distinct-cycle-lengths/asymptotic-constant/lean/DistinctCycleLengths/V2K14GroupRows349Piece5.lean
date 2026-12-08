module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2797
public import DistinctCycleLengths.V2K14LargeTape382
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2797

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2797 : RowHistogram (V2K14MovingAffine21.part13[5]) := by
  let r := V2K14MovingAffine21.part13[5]
  let s := (LargeSpectra.data382.fromTape LargeSpectra.valid382 LargeSpectra.unique382 LargeSpectra.Tape382.bits LargeSpectra.Tape382.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data382.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2797.groups R2797.strict
  · rw [show r.sourceIndex = 2841 by decide +kernel]
    exact R2797.catalogue_report
  · exact physical_grouped r s.data.masks 16384 R2797.tape R2797.word (masks_on_tape LargeSpectra.data382 LargeSpectra.valid382 LargeSpectra.unique382 LargeSpectra.Tape382.bits LargeSpectra.Tape382.valid) R2797.groups
      R2797.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2797.weights by decide +kernel]
        exact R2797.endpoints_ok) (sorted_of_strict _ R2797.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
