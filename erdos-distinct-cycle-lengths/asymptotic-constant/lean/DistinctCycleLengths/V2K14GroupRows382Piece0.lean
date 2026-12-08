module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3056
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence3057
public import DistinctCycleLengths.V2K14Shape03
public import DistinctCycleLengths.V2K14GroupEvidence3058
public import DistinctCycleLengths.V2K14GroupEvidence3059
public import DistinctCycleLengths.V2K14Shape27

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3056 : RowHistogram (V2K14MovingAffine23.part14[0]) := by
  let r := V2K14MovingAffine23.part14[0]
  let s := Spectra.shape112
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3056.groups R3056.strict
  · rw [show r.sourceIndex = 3100 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R3056.tape R3056.word (explicit_masks _) R3056.groups
      R3056.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3056.weights by decide +kernel]
        exact R3056.endpoints_ok) (sorted_of_strict _ R3056.strict)

theorem row3057 : RowHistogram (V2K14MovingAffine23.part14[1]) := by
  let r := V2K14MovingAffine23.part14[1]
  let s := Spectra.shape14
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3057.groups R3057.strict
  · rw [show r.sourceIndex = 3101 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R3057.tape R3057.word (explicit_masks _) R3057.groups
      R3057.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3057.weights by decide +kernel]
        exact R3057.endpoints_ok) (sorted_of_strict _ R3057.strict)

theorem row3058 : RowHistogram (V2K14MovingAffine23.part14[2]) := by
  let r := V2K14MovingAffine23.part14[2]
  let s := Spectra.shape12
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3058.groups R3058.strict
  · rw [show r.sourceIndex = 3102 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R3058.tape R3058.word (explicit_masks _) R3058.groups
      R3058.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3058.weights by decide +kernel]
        exact R3058.endpoints_ok) (sorted_of_strict _ R3058.strict)

theorem row3059 : RowHistogram (V2K14MovingAffine23.part14[3]) := by
  let r := V2K14MovingAffine23.part14[3]
  let s := Spectra.shape111
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3059.groups R3059.strict
  · rw [show r.sourceIndex = 3103 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R3059.tape R3059.word (explicit_masks _) R3059.groups
      R3059.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3059.weights by decide +kernel]
        exact R3059.endpoints_ok) (sorted_of_strict _ R3059.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
