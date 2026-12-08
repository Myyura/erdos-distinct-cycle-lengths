module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3060
public import DistinctCycleLengths.V2K14Shape02
public import DistinctCycleLengths.V2K14GroupEvidence3061
public import DistinctCycleLengths.V2K14Shape08
public import DistinctCycleLengths.V2K14GroupEvidence3062
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence3063
public import DistinctCycleLengths.V2K14Shape01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3060 : RowHistogram (V2K14MovingAffine23.part14[4]) := by
  let r := V2K14MovingAffine23.part14[4]
  let s := Spectra.shape8
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3060.groups R3060.strict
  · rw [show r.sourceIndex = 3104 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R3060.tape R3060.word (explicit_masks _) R3060.groups
      R3060.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3060.weights by decide +kernel]
        exact R3060.endpoints_ok) (sorted_of_strict _ R3060.strict)

theorem row3061 : RowHistogram (V2K14MovingAffine23.part14[5]) := by
  let r := V2K14MovingAffine23.part14[5]
  let s := Spectra.shape35
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3061.groups R3061.strict
  · rw [show r.sourceIndex = 3105 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R3061.tape R3061.word (explicit_masks _) R3061.groups
      R3061.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3061.weights by decide +kernel]
        exact R3061.endpoints_ok) (sorted_of_strict _ R3061.strict)

theorem row3062 : RowHistogram (V2K14MovingAffine23.part14[6]) := by
  let r := V2K14MovingAffine23.part14[6]
  let s := Spectra.shape114
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3062.groups R3062.strict
  · rw [show r.sourceIndex = 3106 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R3062.tape R3062.word (explicit_masks _) R3062.groups
      R3062.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3062.weights by decide +kernel]
        exact R3062.endpoints_ok) (sorted_of_strict _ R3062.strict)

theorem row3063 : RowHistogram (V2K14MovingAffine23.part14[7]) := by
  let r := V2K14MovingAffine23.part14[7]
  let s := Spectra.shape7
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3063.groups R3063.strict
  · rw [show r.sourceIndex = 3107 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R3063.tape R3063.word (explicit_masks _) R3063.groups
      R3063.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3063.weights by decide +kernel]
        exact R3063.endpoints_ok) (sorted_of_strict _ R3063.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
