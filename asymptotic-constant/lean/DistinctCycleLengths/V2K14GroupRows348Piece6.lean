module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2790
public import DistinctCycleLengths.V2K14LargeTape373
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2790

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2790 : RowHistogram (V2K14MovingAffine21.part12[6]) := by
  let r := V2K14MovingAffine21.part12[6]
  let s := (LargeSpectra.data373.fromTape LargeSpectra.valid373 LargeSpectra.unique373 LargeSpectra.Tape373.bits LargeSpectra.Tape373.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data373.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2790.groups R2790.strict
  · rw [show r.sourceIndex = 2834 by decide +kernel]
    exact R2790.catalogue_report
  · exact physical_grouped r s.data.masks 16384 R2790.tape R2790.word (masks_on_tape LargeSpectra.data373 LargeSpectra.valid373 LargeSpectra.unique373 LargeSpectra.Tape373.bits LargeSpectra.Tape373.valid) R2790.groups
      R2790.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2790.weights by decide +kernel]
        exact R2790.endpoints_ok) (sorted_of_strict _ R2790.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
