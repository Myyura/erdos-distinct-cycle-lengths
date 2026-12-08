module
public import DistinctCycleLengths.V2K14MovingAffine00
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0000
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0001
public import DistinctCycleLengths.V2K14GroupEvidence0002
public import DistinctCycleLengths.V2K14Shape21
public import DistinctCycleLengths.V2K14GroupEvidence0003
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0004
public import DistinctCycleLengths.V2K14GroupEvidence0005
public import DistinctCycleLengths.V2K14GroupEvidence0006
public import DistinctCycleLengths.V2K14GroupEvidence0007
public import DistinctCycleLengths.V2K14Shape00

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row0 : RowHistogram (V2K14MovingAffine00.part0[0]) := by
  let r := V2K14MovingAffine00.part0[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R0.groups R0.strict
  · rw [show r.sourceIndex = 5 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R0.tape R0.word (explicit_masks _) R0.groups
      R0.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R0.weights by decide +kernel]
        exact R0.endpoints_ok) (sorted_of_strict _ R0.strict)

theorem row1 : RowHistogram (V2K14MovingAffine00.part0[1]) := by
  let r := V2K14MovingAffine00.part0[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1.groups R1.strict
  · rw [show r.sourceIndex = 6 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1.tape R1.word (explicit_masks _) R1.groups
      R1.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1.weights by decide +kernel]
        exact R1.endpoints_ok) (sorted_of_strict _ R1.strict)

theorem row2 : RowHistogram (V2K14MovingAffine00.part0[2]) := by
  let r := V2K14MovingAffine00.part0[2]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2.groups R2.strict
  · rw [show r.sourceIndex = 7 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R2.tape R2.word (explicit_masks _) R2.groups
      R2.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2.weights by decide +kernel]
        exact R2.endpoints_ok) (sorted_of_strict _ R2.strict)

theorem row3 : RowHistogram (V2K14MovingAffine00.part0[3]) := by
  let r := V2K14MovingAffine00.part0[3]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3.groups R3.strict
  · rw [show r.sourceIndex = 8 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R3.tape R3.word (explicit_masks _) R3.groups
      R3.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3.weights by decide +kernel]
        exact R3.endpoints_ok) (sorted_of_strict _ R3.strict)

theorem row4 : RowHistogram (V2K14MovingAffine00.part0[4]) := by
  let r := V2K14MovingAffine00.part0[4]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R4.groups R4.strict
  · rw [show r.sourceIndex = 9 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R4.tape R4.word (explicit_masks _) R4.groups
      R4.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R4.weights by decide +kernel]
        exact R4.endpoints_ok) (sorted_of_strict _ R4.strict)

theorem row5 : RowHistogram (V2K14MovingAffine00.part0[5]) := by
  let r := V2K14MovingAffine00.part0[5]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R5.groups R5.strict
  · rw [show r.sourceIndex = 10 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R5.tape R5.word (explicit_masks _) R5.groups
      R5.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R5.weights by decide +kernel]
        exact R5.endpoints_ok) (sorted_of_strict _ R5.strict)

theorem row6 : RowHistogram (V2K14MovingAffine00.part0[6]) := by
  let r := V2K14MovingAffine00.part0[6]
  let s := Spectra.shape118
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R6.groups R6.strict
  · rw [show r.sourceIndex = 11 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R6.tape R6.word (explicit_masks _) R6.groups
      R6.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R6.weights by decide +kernel]
        exact R6.endpoints_ok) (sorted_of_strict _ R6.strict)

theorem row7 : RowHistogram (V2K14MovingAffine00.part0[7]) := by
  let r := V2K14MovingAffine00.part0[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R7.groups R7.strict
  · rw [show r.sourceIndex = 12 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R7.tape R7.word (explicit_masks _) R7.groups
      R7.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R7.weights by decide +kernel]
        exact R7.endpoints_ok) (sorted_of_strict _ R7.strict)

theorem V2K14GroupRows000_covered : ∀ r ∈ V2K14MovingAffine00.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7

end DistinctCycleLengths.V2K14Moving.GroupChecks
