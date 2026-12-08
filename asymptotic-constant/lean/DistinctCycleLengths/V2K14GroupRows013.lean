module
public import DistinctCycleLengths.V2K14MovingAffine00
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0104
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0105
public import DistinctCycleLengths.V2K14GroupEvidence0106
public import DistinctCycleLengths.V2K14GroupEvidence0107
public import DistinctCycleLengths.V2K14GroupEvidence0108
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0109
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0110
public import DistinctCycleLengths.V2K14GroupEvidence0111

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row104 : RowHistogram (V2K14MovingAffine00.part13[0]) := by
  let r := V2K14MovingAffine00.part13[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R104.groups R104.strict
  · rw [show r.sourceIndex = 135 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R104.tape R104.word (explicit_masks _) R104.groups
      R104.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R104.weights by decide +kernel]
        exact R104.endpoints_ok) (sorted_of_strict _ R104.strict)

theorem row105 : RowHistogram (V2K14MovingAffine00.part13[1]) := by
  let r := V2K14MovingAffine00.part13[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R105.groups R105.strict
  · rw [show r.sourceIndex = 136 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R105.tape R105.word (explicit_masks _) R105.groups
      R105.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R105.weights by decide +kernel]
        exact R105.endpoints_ok) (sorted_of_strict _ R105.strict)

theorem row106 : RowHistogram (V2K14MovingAffine00.part13[2]) := by
  let r := V2K14MovingAffine00.part13[2]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R106.groups R106.strict
  · rw [show r.sourceIndex = 137 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R106.tape R106.word (explicit_masks _) R106.groups
      R106.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R106.weights by decide +kernel]
        exact R106.endpoints_ok) (sorted_of_strict _ R106.strict)

theorem row107 : RowHistogram (V2K14MovingAffine00.part13[3]) := by
  let r := V2K14MovingAffine00.part13[3]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R107.groups R107.strict
  · rw [show r.sourceIndex = 138 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R107.tape R107.word (explicit_masks _) R107.groups
      R107.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R107.weights by decide +kernel]
        exact R107.endpoints_ok) (sorted_of_strict _ R107.strict)

theorem row108 : RowHistogram (V2K14MovingAffine00.part13[4]) := by
  let r := V2K14MovingAffine00.part13[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R108.groups R108.strict
  · rw [show r.sourceIndex = 139 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R108.tape R108.word (explicit_masks _) R108.groups
      R108.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R108.weights by decide +kernel]
        exact R108.endpoints_ok) (sorted_of_strict _ R108.strict)

theorem row109 : RowHistogram (V2K14MovingAffine00.part13[5]) := by
  let r := V2K14MovingAffine00.part13[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R109.groups R109.strict
  · rw [show r.sourceIndex = 140 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R109.tape R109.word (explicit_masks _) R109.groups
      R109.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R109.weights by decide +kernel]
        exact R109.endpoints_ok) (sorted_of_strict _ R109.strict)

theorem row110 : RowHistogram (V2K14MovingAffine00.part13[6]) := by
  let r := V2K14MovingAffine00.part13[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R110.groups R110.strict
  · rw [show r.sourceIndex = 141 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R110.tape R110.word (explicit_masks _) R110.groups
      R110.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R110.weights by decide +kernel]
        exact R110.endpoints_ok) (sorted_of_strict _ R110.strict)

theorem row111 : RowHistogram (V2K14MovingAffine00.part13[7]) := by
  let r := V2K14MovingAffine00.part13[7]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R111.groups R111.strict
  · rw [show r.sourceIndex = 142 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R111.tape R111.word (explicit_masks _) R111.groups
      R111.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R111.weights by decide +kernel]
        exact R111.endpoints_ok) (sorted_of_strict _ R111.strict)

theorem V2K14GroupRows013_covered : ∀ r ∈ V2K14MovingAffine00.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row104
  · exact row105
  · exact row106
  · exact row107
  · exact row108
  · exact row109
  · exact row110
  · exact row111

end DistinctCycleLengths.V2K14Moving.GroupChecks
