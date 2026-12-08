module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3036
public import DistinctCycleLengths.V2K14Shape18
public import DistinctCycleLengths.V2K14GroupEvidence3037
public import DistinctCycleLengths.V2K14Shape05
public import DistinctCycleLengths.V2K14GroupEvidence3038
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence3039
public import DistinctCycleLengths.V2K14Shape01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3036 : RowHistogram (V2K14MovingAffine23.part11[4]) := by
  let r := V2K14MovingAffine23.part11[4]
  let s := Spectra.shape74
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3036.groups R3036.strict
  · rw [show r.sourceIndex = 3080 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R3036.tape R3036.word (explicit_masks _) R3036.groups
      R3036.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3036.weights by decide +kernel]
        exact R3036.endpoints_ok) (sorted_of_strict _ R3036.strict)

theorem row3037 : RowHistogram (V2K14MovingAffine23.part11[5]) := by
  let r := V2K14MovingAffine23.part11[5]
  let s := Spectra.shape21
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3037.groups R3037.strict
  · rw [show r.sourceIndex = 3081 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R3037.tape R3037.word (explicit_masks _) R3037.groups
      R3037.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3037.weights by decide +kernel]
        exact R3037.endpoints_ok) (sorted_of_strict _ R3037.strict)

theorem row3038 : RowHistogram (V2K14MovingAffine23.part11[6]) := by
  let r := V2K14MovingAffine23.part11[6]
  let s := Spectra.shape113
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3038.groups R3038.strict
  · rw [show r.sourceIndex = 3082 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R3038.tape R3038.word (explicit_masks _) R3038.groups
      R3038.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3038.weights by decide +kernel]
        exact R3038.endpoints_ok) (sorted_of_strict _ R3038.strict)

theorem row3039 : RowHistogram (V2K14MovingAffine23.part11[7]) := by
  let r := V2K14MovingAffine23.part11[7]
  let s := Spectra.shape7
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3039.groups R3039.strict
  · rw [show r.sourceIndex = 3083 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R3039.tape R3039.word (explicit_masks _) R3039.groups
      R3039.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3039.weights by decide +kernel]
        exact R3039.endpoints_ok) (sorted_of_strict _ R3039.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
