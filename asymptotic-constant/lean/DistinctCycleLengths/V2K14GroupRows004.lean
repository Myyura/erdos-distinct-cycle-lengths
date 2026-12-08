module
public import DistinctCycleLengths.V2K14MovingAffine00
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0032
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0033
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0034
public import DistinctCycleLengths.V2K14GroupEvidence0035
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0036
public import DistinctCycleLengths.V2K14GroupEvidence0037
public import DistinctCycleLengths.V2K14GroupEvidence0038
public import DistinctCycleLengths.V2K14GroupEvidence0039
public import DistinctCycleLengths.V2K14Shape28

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row32 : RowHistogram (V2K14MovingAffine00.part4[0]) := by
  let r := V2K14MovingAffine00.part4[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R32.groups R32.strict
  · rw [show r.sourceIndex = 39 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R32.tape R32.word (explicit_masks _) R32.groups
      R32.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R32.weights by decide +kernel]
        exact R32.endpoints_ok) (sorted_of_strict _ R32.strict)

theorem row33 : RowHistogram (V2K14MovingAffine00.part4[1]) := by
  let r := V2K14MovingAffine00.part4[1]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R33.groups R33.strict
  · rw [show r.sourceIndex = 40 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R33.tape R33.word (explicit_masks _) R33.groups
      R33.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R33.weights by decide +kernel]
        exact R33.endpoints_ok) (sorted_of_strict _ R33.strict)

theorem row34 : RowHistogram (V2K14MovingAffine00.part4[2]) := by
  let r := V2K14MovingAffine00.part4[2]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R34.groups R34.strict
  · rw [show r.sourceIndex = 41 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R34.tape R34.word (explicit_masks _) R34.groups
      R34.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R34.weights by decide +kernel]
        exact R34.endpoints_ok) (sorted_of_strict _ R34.strict)

theorem row35 : RowHistogram (V2K14MovingAffine00.part4[3]) := by
  let r := V2K14MovingAffine00.part4[3]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R35.groups R35.strict
  · rw [show r.sourceIndex = 42 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R35.tape R35.word (explicit_masks _) R35.groups
      R35.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R35.weights by decide +kernel]
        exact R35.endpoints_ok) (sorted_of_strict _ R35.strict)

theorem row36 : RowHistogram (V2K14MovingAffine00.part4[4]) := by
  let r := V2K14MovingAffine00.part4[4]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R36.groups R36.strict
  · rw [show r.sourceIndex = 43 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R36.tape R36.word (explicit_masks _) R36.groups
      R36.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R36.weights by decide +kernel]
        exact R36.endpoints_ok) (sorted_of_strict _ R36.strict)

theorem row37 : RowHistogram (V2K14MovingAffine00.part4[5]) := by
  let r := V2K14MovingAffine00.part4[5]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R37.groups R37.strict
  · rw [show r.sourceIndex = 44 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R37.tape R37.word (explicit_masks _) R37.groups
      R37.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R37.weights by decide +kernel]
        exact R37.endpoints_ok) (sorted_of_strict _ R37.strict)

theorem row38 : RowHistogram (V2K14MovingAffine00.part4[6]) := by
  let r := V2K14MovingAffine00.part4[6]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R38.groups R38.strict
  · rw [show r.sourceIndex = 45 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R38.tape R38.word (explicit_masks _) R38.groups
      R38.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R38.weights by decide +kernel]
        exact R38.endpoints_ok) (sorted_of_strict _ R38.strict)

theorem row39 : RowHistogram (V2K14MovingAffine00.part4[7]) := by
  let r := V2K14MovingAffine00.part4[7]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R39.groups R39.strict
  · rw [show r.sourceIndex = 46 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R39.tape R39.word (explicit_masks _) R39.groups
      R39.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R39.weights by decide +kernel]
        exact R39.endpoints_ok) (sorted_of_strict _ R39.strict)

theorem V2K14GroupRows004_covered : ∀ r ∈ V2K14MovingAffine00.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39

end DistinctCycleLengths.V2K14Moving.GroupChecks
