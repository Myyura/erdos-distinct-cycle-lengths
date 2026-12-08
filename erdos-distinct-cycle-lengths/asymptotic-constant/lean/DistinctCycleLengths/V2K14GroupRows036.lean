module
public import DistinctCycleLengths.V2K14MovingAffine02
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0288
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0289
public import DistinctCycleLengths.V2K14GroupEvidence0290
public import DistinctCycleLengths.V2K14GroupEvidence0291
public import DistinctCycleLengths.V2K14GroupEvidence0292
public import DistinctCycleLengths.V2K14GroupEvidence0293
public import DistinctCycleLengths.V2K14GroupEvidence0294
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence0295

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row288 : RowHistogram (V2K14MovingAffine02.part4[0]) := by
  let r := V2K14MovingAffine02.part4[0]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R288.groups R288.strict
  · rw [show r.sourceIndex = 319 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R288.tape R288.word (explicit_masks _) R288.groups
      R288.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R288.weights by decide +kernel]
        exact R288.endpoints_ok) (sorted_of_strict _ R288.strict)

theorem row289 : RowHistogram (V2K14MovingAffine02.part4[1]) := by
  let r := V2K14MovingAffine02.part4[1]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R289.groups R289.strict
  · rw [show r.sourceIndex = 320 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R289.tape R289.word (explicit_masks _) R289.groups
      R289.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R289.weights by decide +kernel]
        exact R289.endpoints_ok) (sorted_of_strict _ R289.strict)

theorem row290 : RowHistogram (V2K14MovingAffine02.part4[2]) := by
  let r := V2K14MovingAffine02.part4[2]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R290.groups R290.strict
  · rw [show r.sourceIndex = 321 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R290.tape R290.word (explicit_masks _) R290.groups
      R290.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R290.weights by decide +kernel]
        exact R290.endpoints_ok) (sorted_of_strict _ R290.strict)

theorem row291 : RowHistogram (V2K14MovingAffine02.part4[3]) := by
  let r := V2K14MovingAffine02.part4[3]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R291.groups R291.strict
  · rw [show r.sourceIndex = 322 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R291.tape R291.word (explicit_masks _) R291.groups
      R291.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R291.weights by decide +kernel]
        exact R291.endpoints_ok) (sorted_of_strict _ R291.strict)

theorem row292 : RowHistogram (V2K14MovingAffine02.part4[4]) := by
  let r := V2K14MovingAffine02.part4[4]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R292.groups R292.strict
  · rw [show r.sourceIndex = 323 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R292.tape R292.word (explicit_masks _) R292.groups
      R292.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R292.weights by decide +kernel]
        exact R292.endpoints_ok) (sorted_of_strict _ R292.strict)

theorem row293 : RowHistogram (V2K14MovingAffine02.part4[5]) := by
  let r := V2K14MovingAffine02.part4[5]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R293.groups R293.strict
  · rw [show r.sourceIndex = 324 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R293.tape R293.word (explicit_masks _) R293.groups
      R293.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R293.weights by decide +kernel]
        exact R293.endpoints_ok) (sorted_of_strict _ R293.strict)

theorem row294 : RowHistogram (V2K14MovingAffine02.part4[6]) := by
  let r := V2K14MovingAffine02.part4[6]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R294.groups R294.strict
  · rw [show r.sourceIndex = 325 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R294.tape R294.word (explicit_masks _) R294.groups
      R294.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R294.weights by decide +kernel]
        exact R294.endpoints_ok) (sorted_of_strict _ R294.strict)

theorem row295 : RowHistogram (V2K14MovingAffine02.part4[7]) := by
  let r := V2K14MovingAffine02.part4[7]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R295.groups R295.strict
  · rw [show r.sourceIndex = 326 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R295.tape R295.word (explicit_masks _) R295.groups
      R295.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R295.weights by decide +kernel]
        exact R295.endpoints_ok) (sorted_of_strict _ R295.strict)

theorem V2K14GroupRows036_covered : ∀ r ∈ V2K14MovingAffine02.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row288
  · exact row289
  · exact row290
  · exact row291
  · exact row292
  · exact row293
  · exact row294
  · exact row295

end DistinctCycleLengths.V2K14Moving.GroupChecks
