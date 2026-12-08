module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2789
public import DistinctCycleLengths.V2K14LargeTape313
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2789

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2789 : RowHistogram (V2K14MovingAffine21.part12[5]) := by
  let r := V2K14MovingAffine21.part12[5]
  let s := (LargeSpectra.data313.fromTape LargeSpectra.valid313 LargeSpectra.unique313 LargeSpectra.Tape313.bits LargeSpectra.Tape313.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data313.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2789.groups R2789.strict
  · rw [show r.sourceIndex = 2833 by decide +kernel]
    exact R2789.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2789.tape R2789.word (masks_on_tape LargeSpectra.data313 LargeSpectra.valid313 LargeSpectra.unique313 LargeSpectra.Tape313.bits LargeSpectra.Tape313.valid) R2789.groups
      R2789.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2789.weights by decide +kernel]
        exact R2789.endpoints_ok) (sorted_of_strict _ R2789.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
