module
public import DistinctCycleLengths.V2K14MovingAffine24
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3072
public import DistinctCycleLengths.V2K14Shape18
public import DistinctCycleLengths.V2K14GroupEvidence3073
public import DistinctCycleLengths.V2K14Shape05
public import DistinctCycleLengths.V2K14GroupEvidence3074
public import DistinctCycleLengths.V2K14Shape07
public import DistinctCycleLengths.V2K14GroupEvidence3075
public import DistinctCycleLengths.V2K14Shape09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3072 : RowHistogram (V2K14MovingAffine24.part0[0]) := by
  let r := V2K14MovingAffine24.part0[0]
  let s := Spectra.shape74
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3072.groups R3072.strict
  · rw [show r.sourceIndex = 3116 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R3072.tape R3072.word (explicit_masks _) R3072.groups
      R3072.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3072.weights by decide +kernel]
        exact R3072.endpoints_ok) (sorted_of_strict _ R3072.strict)

theorem row3073 : RowHistogram (V2K14MovingAffine24.part0[1]) := by
  let r := V2K14MovingAffine24.part0[1]
  let s := Spectra.shape21
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3073.groups R3073.strict
  · rw [show r.sourceIndex = 3117 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R3073.tape R3073.word (explicit_masks _) R3073.groups
      R3073.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3073.weights by decide +kernel]
        exact R3073.endpoints_ok) (sorted_of_strict _ R3073.strict)

theorem row3074 : RowHistogram (V2K14MovingAffine24.part0[2]) := by
  let r := V2K14MovingAffine24.part0[2]
  let s := Spectra.shape28
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3074.groups R3074.strict
  · rw [show r.sourceIndex = 3118 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R3074.tape R3074.word (explicit_masks _) R3074.groups
      R3074.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3074.weights by decide +kernel]
        exact R3074.endpoints_ok) (sorted_of_strict _ R3074.strict)

theorem row3075 : RowHistogram (V2K14MovingAffine24.part0[3]) := by
  let r := V2K14MovingAffine24.part0[3]
  let s := Spectra.shape37
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3075.groups R3075.strict
  · rw [show r.sourceIndex = 3119 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R3075.tape R3075.word (explicit_masks _) R3075.groups
      R3075.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3075.weights by decide +kernel]
        exact R3075.endpoints_ok) (sorted_of_strict _ R3075.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
