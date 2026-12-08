module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2785
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2BandMarkedTape

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2785 : RowHistogram (V2K14MovingAffine21.part12[1]) := by
  let r := V2K14MovingAffine21.part12[1]
  let s := (LargeSpectra.data79.fromTape LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data79.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2785.groups R2785.strict
  · rw [show r.sourceIndex = 2829 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2785.tape R2785.word (masks_on_tape LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2785.groups
      R2785.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R2785.weights by decide +kernel]
        exact R2785.endpoints_ok) (sorted_of_strict _ R2785.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
