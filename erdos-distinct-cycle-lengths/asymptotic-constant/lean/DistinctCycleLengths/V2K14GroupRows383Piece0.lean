module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3064
public import DistinctCycleLengths.V2K14Shape06
public import DistinctCycleLengths.V2K14GroupEvidence3065
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence3066
public import DistinctCycleLengths.V2K14Shape08
public import DistinctCycleLengths.V2K14GroupEvidence3067
public import DistinctCycleLengths.V2K14Shape02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3064 : RowHistogram (V2K14MovingAffine23.part15[0]) := by
  let r := V2K14MovingAffine23.part15[0]
  let s := Spectra.shape24
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3064.groups R3064.strict
  · rw [show r.sourceIndex = 3108 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R3064.tape R3064.word (explicit_masks _) R3064.groups
      R3064.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3064.weights by decide +kernel]
        exact R3064.endpoints_ok) (sorted_of_strict _ R3064.strict)

theorem row3065 : RowHistogram (V2K14MovingAffine23.part15[1]) := by
  let r := V2K14MovingAffine23.part15[1]
  let s := Spectra.shape104
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3065.groups R3065.strict
  · rw [show r.sourceIndex = 3109 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R3065.tape R3065.word (explicit_masks _) R3065.groups
      R3065.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3065.weights by decide +kernel]
        exact R3065.endpoints_ok) (sorted_of_strict _ R3065.strict)

theorem row3066 : RowHistogram (V2K14MovingAffine23.part15[2]) := by
  let r := V2K14MovingAffine23.part15[2]
  let s := Spectra.shape33
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3066.groups R3066.strict
  · rw [show r.sourceIndex = 3110 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R3066.tape R3066.word (explicit_masks _) R3066.groups
      R3066.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3066.weights by decide +kernel]
        exact R3066.endpoints_ok) (sorted_of_strict _ R3066.strict)

theorem row3067 : RowHistogram (V2K14MovingAffine23.part15[3]) := by
  let r := V2K14MovingAffine23.part15[3]
  let s := Spectra.shape8
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3067.groups R3067.strict
  · rw [show r.sourceIndex = 3111 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R3067.tape R3067.word (explicit_masks _) R3067.groups
      R3067.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3067.weights by decide +kernel]
        exact R3067.endpoints_ok) (sorted_of_strict _ R3067.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
