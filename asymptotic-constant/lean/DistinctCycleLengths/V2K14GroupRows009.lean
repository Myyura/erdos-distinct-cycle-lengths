module
public import DistinctCycleLengths.V2K14MovingAffine00
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0072
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0073
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0074
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0075
public import DistinctCycleLengths.V2K14GroupEvidence0076
public import DistinctCycleLengths.V2K14GroupEvidence0077
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0078
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence0079
public import DistinctCycleLengths.V2K14Shape13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row72 : RowHistogram (V2K14MovingAffine00.part9[0]) := by
  let r := V2K14MovingAffine00.part9[0]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R72.groups R72.strict
  · rw [show r.sourceIndex = 87 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R72.tape R72.word (explicit_masks _) R72.groups
      R72.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R72.weights by decide +kernel]
        exact R72.endpoints_ok) (sorted_of_strict _ R72.strict)

theorem row73 : RowHistogram (V2K14MovingAffine00.part9[1]) := by
  let r := V2K14MovingAffine00.part9[1]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R73.groups R73.strict
  · rw [show r.sourceIndex = 88 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R73.tape R73.word (explicit_masks _) R73.groups
      R73.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R73.weights by decide +kernel]
        exact R73.endpoints_ok) (sorted_of_strict _ R73.strict)

theorem row74 : RowHistogram (V2K14MovingAffine00.part9[2]) := by
  let r := V2K14MovingAffine00.part9[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R74.groups R74.strict
  · rw [show r.sourceIndex = 89 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R74.tape R74.word (explicit_masks _) R74.groups
      R74.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R74.weights by decide +kernel]
        exact R74.endpoints_ok) (sorted_of_strict _ R74.strict)

theorem row75 : RowHistogram (V2K14MovingAffine00.part9[3]) := by
  let r := V2K14MovingAffine00.part9[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R75.groups R75.strict
  · rw [show r.sourceIndex = 90 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R75.tape R75.word (explicit_masks _) R75.groups
      R75.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R75.weights by decide +kernel]
        exact R75.endpoints_ok) (sorted_of_strict _ R75.strict)

theorem row76 : RowHistogram (V2K14MovingAffine00.part9[4]) := by
  let r := V2K14MovingAffine00.part9[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R76.groups R76.strict
  · rw [show r.sourceIndex = 91 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R76.tape R76.word (explicit_masks _) R76.groups
      R76.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R76.weights by decide +kernel]
        exact R76.endpoints_ok) (sorted_of_strict _ R76.strict)

theorem row77 : RowHistogram (V2K14MovingAffine00.part9[5]) := by
  let r := V2K14MovingAffine00.part9[5]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R77.groups R77.strict
  · rw [show r.sourceIndex = 94 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R77.tape R77.word (explicit_masks _) R77.groups
      R77.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R77.weights by decide +kernel]
        exact R77.endpoints_ok) (sorted_of_strict _ R77.strict)

theorem row78 : RowHistogram (V2K14MovingAffine00.part9[6]) := by
  let r := V2K14MovingAffine00.part9[6]
  let s := Spectra.shape132
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R78.groups R78.strict
  · rw [show r.sourceIndex = 95 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R78.tape R78.word (explicit_masks _) R78.groups
      R78.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R78.weights by decide +kernel]
        exact R78.endpoints_ok) (sorted_of_strict _ R78.strict)

theorem row79 : RowHistogram (V2K14MovingAffine00.part9[7]) := by
  let r := V2K14MovingAffine00.part9[7]
  let s := Spectra.shape52
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R79.groups R79.strict
  · rw [show r.sourceIndex = 96 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R79.tape R79.word (explicit_masks _) R79.groups
      R79.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R79.weights by decide +kernel]
        exact R79.endpoints_ok) (sorted_of_strict _ R79.strict)

theorem V2K14GroupRows009_covered : ∀ r ∈ V2K14MovingAffine00.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79

end DistinctCycleLengths.V2K14Moving.GroupChecks
