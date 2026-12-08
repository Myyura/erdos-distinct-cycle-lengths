module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3068
public import DistinctCycleLengths.V2K14Shape02
public import DistinctCycleLengths.V2K14GroupEvidence3069
public import DistinctCycleLengths.V2K14Shape07
public import DistinctCycleLengths.V2K14GroupEvidence3070
public import DistinctCycleLengths.V2K14GroupEvidence3071

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3068 : RowHistogram (V2K14MovingAffine23.part15[4]) := by
  let r := V2K14MovingAffine23.part15[4]
  let s := Spectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3068.groups R3068.strict
  · rw [show r.sourceIndex = 3112 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R3068.tape R3068.word (explicit_masks _) R3068.groups
      R3068.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3068.weights by decide +kernel]
        exact R3068.endpoints_ok) (sorted_of_strict _ R3068.strict)

theorem row3069 : RowHistogram (V2K14MovingAffine23.part15[5]) := by
  let r := V2K14MovingAffine23.part15[5]
  let s := Spectra.shape30
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3069.groups R3069.strict
  · rw [show r.sourceIndex = 3113 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R3069.tape R3069.word (explicit_masks _) R3069.groups
      R3069.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3069.weights by decide +kernel]
        exact R3069.endpoints_ok) (sorted_of_strict _ R3069.strict)

theorem row3070 : RowHistogram (V2K14MovingAffine23.part15[6]) := by
  let r := V2K14MovingAffine23.part15[6]
  let s := Spectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3070.groups R3070.strict
  · rw [show r.sourceIndex = 3114 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R3070.tape R3070.word (explicit_masks _) R3070.groups
      R3070.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3070.weights by decide +kernel]
        exact R3070.endpoints_ok) (sorted_of_strict _ R3070.strict)

theorem row3071 : RowHistogram (V2K14MovingAffine23.part15[7]) := by
  let r := V2K14MovingAffine23.part15[7]
  let s := Spectra.shape30
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3071.groups R3071.strict
  · rw [show r.sourceIndex = 3115 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R3071.tape R3071.word (explicit_masks _) R3071.groups
      R3071.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3071.weights by decide +kernel]
        exact R3071.endpoints_ok) (sorted_of_strict _ R3071.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
