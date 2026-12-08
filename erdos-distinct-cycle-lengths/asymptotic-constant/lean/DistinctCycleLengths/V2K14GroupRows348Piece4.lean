module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2788
public import DistinctCycleLengths.V2K14MidShape128

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2788 : RowHistogram (V2K14MovingAffine21.part12[4]) := by
  let r := V2K14MovingAffine21.part12[4]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2788.groups R2788.strict
  · rw [show r.sourceIndex = 2832 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2788.tape R2788.word (explicit_masks _) R2788.groups
      R2788.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R2788.weights by decide +kernel]
        exact R2788.endpoints_ok) (sorted_of_strict _ R2788.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
