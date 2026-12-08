module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3048
public import DistinctCycleLengths.V2K14Shape03
public import DistinctCycleLengths.V2K14GroupEvidence3049
public import DistinctCycleLengths.V2K14Shape27
public import DistinctCycleLengths.V2K14GroupEvidence3050
public import DistinctCycleLengths.V2K14GroupEvidence3051
public import DistinctCycleLengths.V2K14Shape07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3048 : RowHistogram (V2K14MovingAffine23.part13[0]) := by
  let r := V2K14MovingAffine23.part13[0]
  let s := Spectra.shape13
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3048.groups R3048.strict
  · rw [show r.sourceIndex = 3092 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R3048.tape R3048.word (explicit_masks _) R3048.groups
      R3048.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3048.weights by decide +kernel]
        exact R3048.endpoints_ok) (sorted_of_strict _ R3048.strict)

theorem row3049 : RowHistogram (V2K14MovingAffine23.part13[1]) := by
  let r := V2K14MovingAffine23.part13[1]
  let s := Spectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3049.groups R3049.strict
  · rw [show r.sourceIndex = 3093 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R3049.tape R3049.word (explicit_masks _) R3049.groups
      R3049.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3049.weights by decide +kernel]
        exact R3049.endpoints_ok) (sorted_of_strict _ R3049.strict)

theorem row3050 : RowHistogram (V2K14MovingAffine23.part13[2]) := by
  let r := V2K14MovingAffine23.part13[2]
  let s := Spectra.shape14
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3050.groups R3050.strict
  · rw [show r.sourceIndex = 3094 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R3050.tape R3050.word (explicit_masks _) R3050.groups
      R3050.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3050.weights by decide +kernel]
        exact R3050.endpoints_ok) (sorted_of_strict _ R3050.strict)

theorem row3051 : RowHistogram (V2K14MovingAffine23.part13[3]) := by
  let r := V2K14MovingAffine23.part13[3]
  let s := Spectra.shape31
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3051.groups R3051.strict
  · rw [show r.sourceIndex = 3095 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R3051.tape R3051.word (explicit_masks _) R3051.groups
      R3051.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3051.weights by decide +kernel]
        exact R3051.endpoints_ok) (sorted_of_strict _ R3051.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
