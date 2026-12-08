module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2805
public import DistinctCycleLengths.V2K14LargeTape350
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2805

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2805 : RowHistogram (V2K14MovingAffine21.part14[5]) := by
  let r := V2K14MovingAffine21.part14[5]
  let s := (LargeSpectra.data350.fromTape LargeSpectra.valid350 LargeSpectra.unique350 LargeSpectra.Tape350.bits LargeSpectra.Tape350.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data350.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2805.groups R2805.strict
  · rw [show r.sourceIndex = 2849 by decide +kernel]
    exact R2805.catalogue_report
  · exact physical_grouped r s.data.masks 4096 R2805.tape R2805.word (masks_on_tape LargeSpectra.data350 LargeSpectra.valid350 LargeSpectra.unique350 LargeSpectra.Tape350.bits LargeSpectra.Tape350.valid) R2805.groups
      R2805.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2805.weights by decide +kernel]
        exact R2805.endpoints_ok) (sorted_of_strict _ R2805.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
