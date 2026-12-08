module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3052
public import DistinctCycleLengths.V2K14Shape08
public import DistinctCycleLengths.V2K14GroupEvidence3053
public import DistinctCycleLengths.V2K14Shape02
public import DistinctCycleLengths.V2K14GroupEvidence3054
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence3055
public import DistinctCycleLengths.V2K14Shape06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3052 : RowHistogram (V2K14MovingAffine23.part13[4]) := by
  let r := V2K14MovingAffine23.part13[4]
  let s := Spectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3052.groups R3052.strict
  · rw [show r.sourceIndex = 3096 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R3052.tape R3052.word (explicit_masks _) R3052.groups
      R3052.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3052.weights by decide +kernel]
        exact R3052.endpoints_ok) (sorted_of_strict _ R3052.strict)

theorem row3053 : RowHistogram (V2K14MovingAffine23.part13[5]) := by
  let r := V2K14MovingAffine23.part13[5]
  let s := Spectra.shape11
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3053.groups R3053.strict
  · rw [show r.sourceIndex = 3097 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R3053.tape R3053.word (explicit_masks _) R3053.groups
      R3053.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3053.weights by decide +kernel]
        exact R3053.endpoints_ok) (sorted_of_strict _ R3053.strict)

theorem row3054 : RowHistogram (V2K14MovingAffine23.part13[6]) := by
  let r := V2K14MovingAffine23.part13[6]
  let s := Spectra.shape103
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3054.groups R3054.strict
  · rw [show r.sourceIndex = 3098 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R3054.tape R3054.word (explicit_masks _) R3054.groups
      R3054.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3054.weights by decide +kernel]
        exact R3054.endpoints_ok) (sorted_of_strict _ R3054.strict)

theorem row3055 : RowHistogram (V2K14MovingAffine23.part13[7]) := by
  let r := V2K14MovingAffine23.part13[7]
  let s := Spectra.shape27
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3055.groups R3055.strict
  · rw [show r.sourceIndex = 3099 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R3055.tape R3055.word (explicit_masks _) R3055.groups
      R3055.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3055.weights by decide +kernel]
        exact R3055.endpoints_ok) (sorted_of_strict _ R3055.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
