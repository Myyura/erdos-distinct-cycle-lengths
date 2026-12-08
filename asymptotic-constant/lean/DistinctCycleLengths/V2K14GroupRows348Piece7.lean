module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2791
public import DistinctCycleLengths.V2K14MidShape127

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2791 : RowHistogram (V2K14MovingAffine21.part12[7]) := by
  let r := V2K14MovingAffine21.part12[7]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2791.groups R2791.strict
  · rw [show r.sourceIndex = 2835 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2791.tape R2791.word (explicit_masks _) R2791.groups
      R2791.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2791.weights by decide +kernel]
        exact R2791.endpoints_ok) (sorted_of_strict _ R2791.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
