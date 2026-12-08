module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2807
public import DistinctCycleLengths.V2K14MidShape024

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2807 : RowHistogram (V2K14MovingAffine21.part14[7]) := by
  let r := V2K14MovingAffine21.part14[7]
  let s := MidSpectra.shape24
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2807.groups R2807.strict
  · rw [show r.sourceIndex = 2851 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 95 R2807.tape R2807.word (explicit_masks _) R2807.groups
      R2807.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2807.weights by decide +kernel]
        exact R2807.endpoints_ok) (sorted_of_strict _ R2807.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
