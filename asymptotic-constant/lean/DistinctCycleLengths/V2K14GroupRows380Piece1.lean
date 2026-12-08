module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3044
public import DistinctCycleLengths.V2K14Shape07
public import DistinctCycleLengths.V2K14GroupEvidence3045
public import DistinctCycleLengths.V2K14Shape02
public import DistinctCycleLengths.V2K14GroupEvidence3046
public import DistinctCycleLengths.V2K14GroupEvidence3047
public import DistinctCycleLengths.V2K14Shape01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3044 : RowHistogram (V2K14MovingAffine23.part12[4]) := by
  let r := V2K14MovingAffine23.part12[4]
  let s := Spectra.shape30
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3044.groups R3044.strict
  · rw [show r.sourceIndex = 3088 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R3044.tape R3044.word (explicit_masks _) R3044.groups
      R3044.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3044.weights by decide +kernel]
        exact R3044.endpoints_ok) (sorted_of_strict _ R3044.strict)

theorem row3045 : RowHistogram (V2K14MovingAffine23.part12[5]) := by
  let r := V2K14MovingAffine23.part12[5]
  let s := Spectra.shape9
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3045.groups R3045.strict
  · rw [show r.sourceIndex = 3089 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R3045.tape R3045.word (explicit_masks _) R3045.groups
      R3045.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3045.weights by decide +kernel]
        exact R3045.endpoints_ok) (sorted_of_strict _ R3045.strict)

theorem row3046 : RowHistogram (V2K14MovingAffine23.part12[6]) := by
  let r := V2K14MovingAffine23.part12[6]
  let s := Spectra.shape29
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3046.groups R3046.strict
  · rw [show r.sourceIndex = 3090 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R3046.tape R3046.word (explicit_masks _) R3046.groups
      R3046.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3046.weights by decide +kernel]
        exact R3046.endpoints_ok) (sorted_of_strict _ R3046.strict)

theorem row3047 : RowHistogram (V2K14MovingAffine23.part12[7]) := by
  let r := V2K14MovingAffine23.part12[7]
  let s := Spectra.shape7
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3047.groups R3047.strict
  · rw [show r.sourceIndex = 3091 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R3047.tape R3047.word (explicit_masks _) R3047.groups
      R3047.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3047.weights by decide +kernel]
        exact R3047.endpoints_ok) (sorted_of_strict _ R3047.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
