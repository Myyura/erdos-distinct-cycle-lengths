module
public import DistinctCycleLengths.V2K14MovingAffine02
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0280
public import DistinctCycleLengths.V2K14Shape14
public import DistinctCycleLengths.V2K14GroupEvidence0281
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence0282
public import DistinctCycleLengths.V2K14GroupEvidence0283
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0284
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0285
public import DistinctCycleLengths.V2K14GroupEvidence0286
public import DistinctCycleLengths.V2K14GroupEvidence0287

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row280 : RowHistogram (V2K14MovingAffine02.part3[0]) := by
  let r := V2K14MovingAffine02.part3[0]
  let s := Spectra.shape59
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R280.groups R280.strict
  · rw [show r.sourceIndex = 311 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R280.tape R280.word (explicit_masks _) R280.groups
      R280.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R280.weights by decide +kernel]
        exact R280.endpoints_ok) (sorted_of_strict _ R280.strict)

theorem row281 : RowHistogram (V2K14MovingAffine02.part3[1]) := by
  let r := V2K14MovingAffine02.part3[1]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R281.groups R281.strict
  · rw [show r.sourceIndex = 312 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R281.tape R281.word (explicit_masks _) R281.groups
      R281.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R281.weights by decide +kernel]
        exact R281.endpoints_ok) (sorted_of_strict _ R281.strict)

theorem row282 : RowHistogram (V2K14MovingAffine02.part3[2]) := by
  let r := V2K14MovingAffine02.part3[2]
  let s := Spectra.shape58
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R282.groups R282.strict
  · rw [show r.sourceIndex = 313 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R282.tape R282.word (explicit_masks _) R282.groups
      R282.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R282.weights by decide +kernel]
        exact R282.endpoints_ok) (sorted_of_strict _ R282.strict)

theorem row283 : RowHistogram (V2K14MovingAffine02.part3[3]) := by
  let r := V2K14MovingAffine02.part3[3]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R283.groups R283.strict
  · rw [show r.sourceIndex = 314 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R283.tape R283.word (explicit_masks _) R283.groups
      R283.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R283.weights by decide +kernel]
        exact R283.endpoints_ok) (sorted_of_strict _ R283.strict)

theorem row284 : RowHistogram (V2K14MovingAffine02.part3[4]) := by
  let r := V2K14MovingAffine02.part3[4]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R284.groups R284.strict
  · rw [show r.sourceIndex = 315 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R284.tape R284.word (explicit_masks _) R284.groups
      R284.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R284.weights by decide +kernel]
        exact R284.endpoints_ok) (sorted_of_strict _ R284.strict)

theorem row285 : RowHistogram (V2K14MovingAffine02.part3[5]) := by
  let r := V2K14MovingAffine02.part3[5]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R285.groups R285.strict
  · rw [show r.sourceIndex = 316 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R285.tape R285.word (explicit_masks _) R285.groups
      R285.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R285.weights by decide +kernel]
        exact R285.endpoints_ok) (sorted_of_strict _ R285.strict)

theorem row286 : RowHistogram (V2K14MovingAffine02.part3[6]) := by
  let r := V2K14MovingAffine02.part3[6]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R286.groups R286.strict
  · rw [show r.sourceIndex = 317 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R286.tape R286.word (explicit_masks _) R286.groups
      R286.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R286.weights by decide +kernel]
        exact R286.endpoints_ok) (sorted_of_strict _ R286.strict)

theorem row287 : RowHistogram (V2K14MovingAffine02.part3[7]) := by
  let r := V2K14MovingAffine02.part3[7]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R287.groups R287.strict
  · rw [show r.sourceIndex = 318 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R287.tape R287.word (explicit_masks _) R287.groups
      R287.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R287.weights by decide +kernel]
        exact R287.endpoints_ok) (sorted_of_strict _ R287.strict)

theorem V2K14GroupRows035_covered : ∀ r ∈ V2K14MovingAffine02.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row280
  · exact row281
  · exact row282
  · exact row283
  · exact row284
  · exact row285
  · exact row286
  · exact row287

end DistinctCycleLengths.V2K14Moving.GroupChecks
