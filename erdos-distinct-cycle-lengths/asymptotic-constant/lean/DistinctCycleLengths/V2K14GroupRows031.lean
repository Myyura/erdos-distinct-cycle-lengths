module
public import DistinctCycleLengths.V2K14MovingAffine01
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0248
public import DistinctCycleLengths.V2K14Shape40
public import DistinctCycleLengths.V2K14GroupEvidence0249
public import DistinctCycleLengths.V2K14GroupEvidence0250
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence0251
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0252
public import DistinctCycleLengths.V2K14GroupEvidence0253
public import DistinctCycleLengths.V2K14GroupEvidence0254
public import DistinctCycleLengths.V2K14GroupEvidence0255

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row248 : RowHistogram (V2K14MovingAffine01.part15[0]) := by
  let r := V2K14MovingAffine01.part15[0]
  let s := Spectra.shape160
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R248.groups R248.strict
  · rw [show r.sourceIndex = 279 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R248.tape R248.word (explicit_masks _) R248.groups
      R248.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R248.weights by decide +kernel]
        exact R248.endpoints_ok) (sorted_of_strict _ R248.strict)

theorem row249 : RowHistogram (V2K14MovingAffine01.part15[1]) := by
  let r := V2K14MovingAffine01.part15[1]
  let s := Spectra.shape160
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R249.groups R249.strict
  · rw [show r.sourceIndex = 280 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R249.tape R249.word (explicit_masks _) R249.groups
      R249.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R249.weights by decide +kernel]
        exact R249.endpoints_ok) (sorted_of_strict _ R249.strict)

theorem row250 : RowHistogram (V2K14MovingAffine01.part15[2]) := by
  let r := V2K14MovingAffine01.part15[2]
  let s := Spectra.shape158
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R250.groups R250.strict
  · rw [show r.sourceIndex = 281 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R250.tape R250.word (explicit_masks _) R250.groups
      R250.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R250.weights by decide +kernel]
        exact R250.endpoints_ok) (sorted_of_strict _ R250.strict)

theorem row251 : RowHistogram (V2K14MovingAffine01.part15[3]) := by
  let r := V2K14MovingAffine01.part15[3]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R251.groups R251.strict
  · rw [show r.sourceIndex = 282 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R251.tape R251.word (explicit_masks _) R251.groups
      R251.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R251.weights by decide +kernel]
        exact R251.endpoints_ok) (sorted_of_strict _ R251.strict)

theorem row252 : RowHistogram (V2K14MovingAffine01.part15[4]) := by
  let r := V2K14MovingAffine01.part15[4]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R252.groups R252.strict
  · rw [show r.sourceIndex = 283 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R252.tape R252.word (explicit_masks _) R252.groups
      R252.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R252.weights by decide +kernel]
        exact R252.endpoints_ok) (sorted_of_strict _ R252.strict)

theorem row253 : RowHistogram (V2K14MovingAffine01.part15[5]) := by
  let r := V2K14MovingAffine01.part15[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R253.groups R253.strict
  · rw [show r.sourceIndex = 284 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R253.tape R253.word (explicit_masks _) R253.groups
      R253.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R253.weights by decide +kernel]
        exact R253.endpoints_ok) (sorted_of_strict _ R253.strict)

theorem row254 : RowHistogram (V2K14MovingAffine01.part15[6]) := by
  let r := V2K14MovingAffine01.part15[6]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R254.groups R254.strict
  · rw [show r.sourceIndex = 285 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R254.tape R254.word (explicit_masks _) R254.groups
      R254.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R254.weights by decide +kernel]
        exact R254.endpoints_ok) (sorted_of_strict _ R254.strict)

theorem row255 : RowHistogram (V2K14MovingAffine01.part15[7]) := by
  let r := V2K14MovingAffine01.part15[7]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R255.groups R255.strict
  · rw [show r.sourceIndex = 286 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R255.tape R255.word (explicit_masks _) R255.groups
      R255.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R255.weights by decide +kernel]
        exact R255.endpoints_ok) (sorted_of_strict _ R255.strict)

theorem V2K14GroupRows031_covered : ∀ r ∈ V2K14MovingAffine01.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row248
  · exact row249
  · exact row250
  · exact row251
  · exact row252
  · exact row253
  · exact row254
  · exact row255

end DistinctCycleLengths.V2K14Moving.GroupChecks
