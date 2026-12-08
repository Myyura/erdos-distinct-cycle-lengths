module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2794
public import DistinctCycleLengths.V2K14LargeTape129
public import DistinctCycleLengths.V2BandMarkedTape

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2794 : RowHistogram (V2K14MovingAffine21.part13[2]) := by
  let r := V2K14MovingAffine21.part13[2]
  let s := (LargeSpectra.data129.fromTape LargeSpectra.valid129 LargeSpectra.unique129 LargeSpectra.Tape129.bits LargeSpectra.Tape129.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data129.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2794.groups R2794.strict
  · rw [show r.sourceIndex = 2838 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2794.tape R2794.word (masks_on_tape LargeSpectra.data129 LargeSpectra.valid129 LargeSpectra.unique129 LargeSpectra.Tape129.bits LargeSpectra.Tape129.valid) R2794.groups
      R2794.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2794.weights by decide +kernel]
        exact R2794.endpoints_ok) (sorted_of_strict _ R2794.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
