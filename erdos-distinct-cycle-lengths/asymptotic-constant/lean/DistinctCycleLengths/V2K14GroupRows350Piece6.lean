module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2806
public import DistinctCycleLengths.V2K14MidShape135

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2806 : RowHistogram (V2K14MovingAffine21.part14[6]) := by
  let r := V2K14MovingAffine21.part14[6]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2806.groups R2806.strict
  · rw [show r.sourceIndex = 2850 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2806.tape R2806.word (explicit_masks _) R2806.groups
      R2806.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2806.weights by decide +kernel]
        exact R2806.endpoints_ok) (sorted_of_strict _ R2806.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
