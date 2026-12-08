module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3040
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence3041
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence3042
public import DistinctCycleLengths.V2K14GroupEvidence3043

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3040 : RowHistogram (V2K14MovingAffine23.part12[0]) := by
  let r := V2K14MovingAffine23.part12[0]
  let s := Spectra.shape113
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3040.groups R3040.strict
  · rw [show r.sourceIndex = 3084 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R3040.tape R3040.word (explicit_masks _) R3040.groups
      R3040.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3040.weights by decide +kernel]
        exact R3040.endpoints_ok) (sorted_of_strict _ R3040.strict)

theorem row3041 : RowHistogram (V2K14MovingAffine23.part12[1]) := by
  let r := V2K14MovingAffine23.part12[1]
  let s := Spectra.shape7
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3041.groups R3041.strict
  · rw [show r.sourceIndex = 3085 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R3041.tape R3041.word (explicit_masks _) R3041.groups
      R3041.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3041.weights by decide +kernel]
        exact R3041.endpoints_ok) (sorted_of_strict _ R3041.strict)

theorem row3042 : RowHistogram (V2K14MovingAffine23.part12[2]) := by
  let r := V2K14MovingAffine23.part12[2]
  let s := Spectra.shape113
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3042.groups R3042.strict
  · rw [show r.sourceIndex = 3086 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R3042.tape R3042.word (explicit_masks _) R3042.groups
      R3042.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3042.weights by decide +kernel]
        exact R3042.endpoints_ok) (sorted_of_strict _ R3042.strict)

theorem row3043 : RowHistogram (V2K14MovingAffine23.part12[3]) := by
  let r := V2K14MovingAffine23.part12[3]
  let s := Spectra.shape7
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3043.groups R3043.strict
  · rw [show r.sourceIndex = 3087 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R3043.tape R3043.word (explicit_masks _) R3043.groups
      R3043.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3043.weights by decide +kernel]
        exact R3043.endpoints_ok) (sorted_of_strict _ R3043.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
