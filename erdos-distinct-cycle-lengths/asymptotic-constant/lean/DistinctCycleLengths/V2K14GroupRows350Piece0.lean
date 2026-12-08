module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2800
public import DistinctCycleLengths.V2K14LargeTape348
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2800

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2800 : RowHistogram (V2K14MovingAffine21.part14[0]) := by
  let r := V2K14MovingAffine21.part14[0]
  let s := (LargeSpectra.data348.fromTape LargeSpectra.valid348 LargeSpectra.unique348 LargeSpectra.Tape348.bits LargeSpectra.Tape348.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data348.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2800.groups R2800.strict
  · rw [show r.sourceIndex = 2844 by decide +kernel]
    exact R2800.catalogue_report
  · exact physical_grouped r s.data.masks 4096 R2800.tape R2800.word (masks_on_tape LargeSpectra.data348 LargeSpectra.valid348 LargeSpectra.unique348 LargeSpectra.Tape348.bits LargeSpectra.Tape348.valid) R2800.groups
      R2800.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2800.weights by decide +kernel]
        exact R2800.endpoints_ok) (sorted_of_strict _ R2800.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
