module
public import DistinctCycleLengths.V2K14MovingAffine00
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0120
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0121
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0122
public import DistinctCycleLengths.V2K14GroupEvidence0123
public import DistinctCycleLengths.V2K14GroupEvidence0124
public import DistinctCycleLengths.V2K14GroupEvidence0125
public import DistinctCycleLengths.V2K14GroupEvidence0126
public import DistinctCycleLengths.V2K14GroupEvidence0127

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row120 : RowHistogram (V2K14MovingAffine00.part15[0]) := by
  let r := V2K14MovingAffine00.part15[0]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R120.groups R120.strict
  · rw [show r.sourceIndex = 151 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R120.tape R120.word (explicit_masks _) R120.groups
      R120.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R120.weights by decide +kernel]
        exact R120.endpoints_ok) (sorted_of_strict _ R120.strict)

theorem row121 : RowHistogram (V2K14MovingAffine00.part15[1]) := by
  let r := V2K14MovingAffine00.part15[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R121.groups R121.strict
  · rw [show r.sourceIndex = 152 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R121.tape R121.word (explicit_masks _) R121.groups
      R121.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R121.weights by decide +kernel]
        exact R121.endpoints_ok) (sorted_of_strict _ R121.strict)

theorem row122 : RowHistogram (V2K14MovingAffine00.part15[2]) := by
  let r := V2K14MovingAffine00.part15[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R122.groups R122.strict
  · rw [show r.sourceIndex = 153 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R122.tape R122.word (explicit_masks _) R122.groups
      R122.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R122.weights by decide +kernel]
        exact R122.endpoints_ok) (sorted_of_strict _ R122.strict)

theorem row123 : RowHistogram (V2K14MovingAffine00.part15[3]) := by
  let r := V2K14MovingAffine00.part15[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R123.groups R123.strict
  · rw [show r.sourceIndex = 154 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R123.tape R123.word (explicit_masks _) R123.groups
      R123.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R123.weights by decide +kernel]
        exact R123.endpoints_ok) (sorted_of_strict _ R123.strict)

theorem row124 : RowHistogram (V2K14MovingAffine00.part15[4]) := by
  let r := V2K14MovingAffine00.part15[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R124.groups R124.strict
  · rw [show r.sourceIndex = 155 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R124.tape R124.word (explicit_masks _) R124.groups
      R124.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R124.weights by decide +kernel]
        exact R124.endpoints_ok) (sorted_of_strict _ R124.strict)

theorem row125 : RowHistogram (V2K14MovingAffine00.part15[5]) := by
  let r := V2K14MovingAffine00.part15[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R125.groups R125.strict
  · rw [show r.sourceIndex = 156 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R125.tape R125.word (explicit_masks _) R125.groups
      R125.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R125.weights by decide +kernel]
        exact R125.endpoints_ok) (sorted_of_strict _ R125.strict)

theorem row126 : RowHistogram (V2K14MovingAffine00.part15[6]) := by
  let r := V2K14MovingAffine00.part15[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R126.groups R126.strict
  · rw [show r.sourceIndex = 157 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R126.tape R126.word (explicit_masks _) R126.groups
      R126.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R126.weights by decide +kernel]
        exact R126.endpoints_ok) (sorted_of_strict _ R126.strict)

theorem row127 : RowHistogram (V2K14MovingAffine00.part15[7]) := by
  let r := V2K14MovingAffine00.part15[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R127.groups R127.strict
  · rw [show r.sourceIndex = 158 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R127.tape R127.word (explicit_masks _) R127.groups
      R127.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R127.weights by decide +kernel]
        exact R127.endpoints_ok) (sorted_of_strict _ R127.strict)

theorem V2K14GroupRows015_covered : ∀ r ∈ V2K14MovingAffine00.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row120
  · exact row121
  · exact row122
  · exact row123
  · exact row124
  · exact row125
  · exact row126
  · exact row127

end DistinctCycleLengths.V2K14Moving.GroupChecks
