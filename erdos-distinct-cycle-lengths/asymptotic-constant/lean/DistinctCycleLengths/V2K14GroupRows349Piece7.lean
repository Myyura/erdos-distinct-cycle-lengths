module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2799
public import DistinctCycleLengths.V2K14LargeTape277
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2799

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2799 : RowHistogram (V2K14MovingAffine21.part13[7]) := by
  let r := V2K14MovingAffine21.part13[7]
  let s := (LargeSpectra.data277.fromTape LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data277.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2799.groups R2799.strict
  · rw [show r.sourceIndex = 2843 by decide +kernel]
    exact R2799.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2799.tape R2799.word (masks_on_tape LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R2799.groups
      R2799.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2799.weights by decide +kernel]
        exact R2799.endpoints_ok) (sorted_of_strict _ R2799.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
