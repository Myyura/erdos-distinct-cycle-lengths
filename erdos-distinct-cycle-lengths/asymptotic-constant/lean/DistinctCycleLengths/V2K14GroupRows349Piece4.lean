module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2796
public import DistinctCycleLengths.V2K14LargeTape353
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2796

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2796 : RowHistogram (V2K14MovingAffine21.part13[4]) := by
  let r := V2K14MovingAffine21.part13[4]
  let s := (LargeSpectra.data353.fromTape LargeSpectra.valid353 LargeSpectra.unique353 LargeSpectra.Tape353.bits LargeSpectra.Tape353.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data353.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2796.groups R2796.strict
  · rw [show r.sourceIndex = 2840 by decide +kernel]
    exact R2796.catalogue_report
  · exact physical_grouped r s.data.masks 8192 R2796.tape R2796.word (masks_on_tape LargeSpectra.data353 LargeSpectra.valid353 LargeSpectra.unique353 LargeSpectra.Tape353.bits LargeSpectra.Tape353.valid) R2796.groups
      R2796.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2796.weights by decide +kernel]
        exact R2796.endpoints_ok) (sorted_of_strict _ R2796.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
