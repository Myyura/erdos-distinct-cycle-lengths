module
public import DistinctCycleLengths.V2K14MovingAffine24
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3076
public import DistinctCycleLengths.V2K14Shape07
public import DistinctCycleLengths.V2K14GroupEvidence3077
public import DistinctCycleLengths.V2K14Shape09
public import DistinctCycleLengths.V2K14GroupEvidence3078
public import DistinctCycleLengths.V2K14GroupEvidence3079

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3076 : RowHistogram (V2K14MovingAffine24.part0[4]) := by
  let r := V2K14MovingAffine24.part0[4]
  let s := Spectra.shape28
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3076.groups R3076.strict
  · rw [show r.sourceIndex = 3120 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R3076.tape R3076.word (explicit_masks _) R3076.groups
      R3076.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3076.weights by decide +kernel]
        exact R3076.endpoints_ok) (sorted_of_strict _ R3076.strict)

theorem row3077 : RowHistogram (V2K14MovingAffine24.part0[5]) := by
  let r := V2K14MovingAffine24.part0[5]
  let s := Spectra.shape37
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3077.groups R3077.strict
  · rw [show r.sourceIndex = 3121 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R3077.tape R3077.word (explicit_masks _) R3077.groups
      R3077.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3077.weights by decide +kernel]
        exact R3077.endpoints_ok) (sorted_of_strict _ R3077.strict)

theorem row3078 : RowHistogram (V2K14MovingAffine24.part0[6]) := by
  let r := V2K14MovingAffine24.part0[6]
  let s := Spectra.shape28
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3078.groups R3078.strict
  · rw [show r.sourceIndex = 3122 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R3078.tape R3078.word (explicit_masks _) R3078.groups
      R3078.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3078.weights by decide +kernel]
        exact R3078.endpoints_ok) (sorted_of_strict _ R3078.strict)

theorem row3079 : RowHistogram (V2K14MovingAffine24.part0[7]) := by
  let r := V2K14MovingAffine24.part0[7]
  let s := Spectra.shape38
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3079.groups R3079.strict
  · rw [show r.sourceIndex = 3123 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R3079.tape R3079.word (explicit_masks _) R3079.groups
      R3079.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3079.weights by decide +kernel]
        exact R3079.endpoints_ok) (sorted_of_strict _ R3079.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
