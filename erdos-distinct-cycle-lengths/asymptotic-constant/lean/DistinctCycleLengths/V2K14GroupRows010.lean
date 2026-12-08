module
public import DistinctCycleLengths.V2K14MovingAffine00
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0080
public import DistinctCycleLengths.V2K14Shape15
public import DistinctCycleLengths.V2K14GroupEvidence0081
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0082
public import DistinctCycleLengths.V2K14GroupEvidence0083
public import DistinctCycleLengths.V2K14GroupEvidence0084
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence0085
public import DistinctCycleLengths.V2K14GroupEvidence0086
public import DistinctCycleLengths.V2K14GroupEvidence0087

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row80 : RowHistogram (V2K14MovingAffine00.part10[0]) := by
  let r := V2K14MovingAffine00.part10[0]
  let s := Spectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R80.groups R80.strict
  · rw [show r.sourceIndex = 97 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R80.tape R80.word (explicit_masks _) R80.groups
      R80.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R80.weights by decide +kernel]
        exact R80.endpoints_ok) (sorted_of_strict _ R80.strict)

theorem row81 : RowHistogram (V2K14MovingAffine00.part10[1]) := by
  let r := V2K14MovingAffine00.part10[1]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R81.groups R81.strict
  · rw [show r.sourceIndex = 98 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R81.tape R81.word (explicit_masks _) R81.groups
      R81.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R81.weights by decide +kernel]
        exact R81.endpoints_ok) (sorted_of_strict _ R81.strict)

theorem row82 : RowHistogram (V2K14MovingAffine00.part10[2]) := by
  let r := V2K14MovingAffine00.part10[2]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R82.groups R82.strict
  · rw [show r.sourceIndex = 99 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R82.tape R82.word (explicit_masks _) R82.groups
      R82.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R82.weights by decide +kernel]
        exact R82.endpoints_ok) (sorted_of_strict _ R82.strict)

theorem row83 : RowHistogram (V2K14MovingAffine00.part10[3]) := by
  let r := V2K14MovingAffine00.part10[3]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R83.groups R83.strict
  · rw [show r.sourceIndex = 100 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R83.tape R83.word (explicit_masks _) R83.groups
      R83.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R83.weights by decide +kernel]
        exact R83.endpoints_ok) (sorted_of_strict _ R83.strict)

theorem row84 : RowHistogram (V2K14MovingAffine00.part10[4]) := by
  let r := V2K14MovingAffine00.part10[4]
  let s := Spectra.shape5
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R84.groups R84.strict
  · rw [show r.sourceIndex = 101 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R84.tape R84.word (explicit_masks _) R84.groups
      R84.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R84.weights by decide +kernel]
        exact R84.endpoints_ok) (sorted_of_strict _ R84.strict)

theorem row85 : RowHistogram (V2K14MovingAffine00.part10[5]) := by
  let r := V2K14MovingAffine00.part10[5]
  let s := Spectra.shape3
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R85.groups R85.strict
  · rw [show r.sourceIndex = 102 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R85.tape R85.word (explicit_masks _) R85.groups
      R85.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R85.weights by decide +kernel]
        exact R85.endpoints_ok) (sorted_of_strict _ R85.strict)

theorem row86 : RowHistogram (V2K14MovingAffine00.part10[6]) := by
  let r := V2K14MovingAffine00.part10[6]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R86.groups R86.strict
  · rw [show r.sourceIndex = 103 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R86.tape R86.word (explicit_masks _) R86.groups
      R86.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R86.weights by decide +kernel]
        exact R86.endpoints_ok) (sorted_of_strict _ R86.strict)

theorem row87 : RowHistogram (V2K14MovingAffine00.part10[7]) := by
  let r := V2K14MovingAffine00.part10[7]
  let s := Spectra.shape3
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R87.groups R87.strict
  · rw [show r.sourceIndex = 104 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R87.tape R87.word (explicit_masks _) R87.groups
      R87.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R87.weights by decide +kernel]
        exact R87.endpoints_ok) (sorted_of_strict _ R87.strict)

theorem V2K14GroupRows010_covered : ∀ r ∈ V2K14MovingAffine00.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87

end DistinctCycleLengths.V2K14Moving.GroupChecks
