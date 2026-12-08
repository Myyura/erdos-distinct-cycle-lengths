module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2798
public import DistinctCycleLengths.V2K14LargeTape386
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2798

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2798 : RowHistogram (V2K14MovingAffine21.part13[6]) := by
  let r := V2K14MovingAffine21.part13[6]
  let s := (LargeSpectra.data386.fromTape LargeSpectra.valid386 LargeSpectra.unique386 LargeSpectra.Tape386.bits LargeSpectra.Tape386.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data386.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2798.groups R2798.strict
  · rw [show r.sourceIndex = 2842 by decide +kernel]
    exact R2798.catalogue_report
  · exact physical_grouped r s.data.masks 16384 R2798.tape R2798.word (masks_on_tape LargeSpectra.data386 LargeSpectra.valid386 LargeSpectra.unique386 LargeSpectra.Tape386.bits LargeSpectra.Tape386.valid) R2798.groups
      R2798.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2798.weights by decide +kernel]
        exact R2798.endpoints_ok) (sorted_of_strict _ R2798.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
