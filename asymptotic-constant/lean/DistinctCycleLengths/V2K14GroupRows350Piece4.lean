module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2804
public import DistinctCycleLengths.V2K14LargeTape347
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2804

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2804 : RowHistogram (V2K14MovingAffine21.part14[4]) := by
  let r := V2K14MovingAffine21.part14[4]
  let s := (LargeSpectra.data347.fromTape LargeSpectra.valid347 LargeSpectra.unique347 LargeSpectra.Tape347.bits LargeSpectra.Tape347.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data347.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2804.groups R2804.strict
  · rw [show r.sourceIndex = 2848 by decide +kernel]
    exact R2804.catalogue_report
  · exact physical_grouped r s.data.masks 4096 R2804.tape R2804.word (masks_on_tape LargeSpectra.data347 LargeSpectra.valid347 LargeSpectra.unique347 LargeSpectra.Tape347.bits LargeSpectra.Tape347.valid) R2804.groups
      R2804.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2804.weights by decide +kernel]
        exact R2804.endpoints_ok) (sorted_of_strict _ R2804.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
