module
public import DistinctCycleLengths.V2K14MovingAffine08
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1104
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence1105
public import DistinctCycleLengths.V2K14Shape11
public import DistinctCycleLengths.V2K14GroupEvidence1106
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1107
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence1108
public import DistinctCycleLengths.V2K14Shape35
public import DistinctCycleLengths.V2K14GroupEvidence1109
public import DistinctCycleLengths.V2K14Shape06
public import DistinctCycleLengths.V2K14GroupEvidence1110
public import DistinctCycleLengths.V2K14Shape15
public import DistinctCycleLengths.V2K14GroupEvidence1111
public import DistinctCycleLengths.V2K14Shape14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1104 : RowHistogram (V2K14MovingAffine08.part10[0]) := by
  let r := V2K14MovingAffine08.part10[0]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1104.groups R1104.strict
  · rw [show r.sourceIndex = 1135 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1104.tape R1104.word (explicit_masks _) R1104.groups
      R1104.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1104.weights by decide +kernel]
        exact R1104.endpoints_ok) (sorted_of_strict _ R1104.strict)

theorem row1105 : RowHistogram (V2K14MovingAffine08.part10[1]) := by
  let r := V2K14MovingAffine08.part10[1]
  let s := Spectra.shape45
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1105.groups R1105.strict
  · rw [show r.sourceIndex = 1136 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1105.tape R1105.word (explicit_masks _) R1105.groups
      R1105.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1105.weights by decide +kernel]
        exact R1105.endpoints_ok) (sorted_of_strict _ R1105.strict)

theorem row1106 : RowHistogram (V2K14MovingAffine08.part10[2]) := by
  let r := V2K14MovingAffine08.part10[2]
  let s := Spectra.shape71
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1106.groups R1106.strict
  · rw [show r.sourceIndex = 1137 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1106.tape R1106.word (explicit_masks _) R1106.groups
      R1106.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1106.weights by decide +kernel]
        exact R1106.endpoints_ok) (sorted_of_strict _ R1106.strict)

theorem row1107 : RowHistogram (V2K14MovingAffine08.part10[3]) := by
  let r := V2K14MovingAffine08.part10[3]
  let s := Spectra.shape107
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1107.groups R1107.strict
  · rw [show r.sourceIndex = 1138 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1107.tape R1107.word (explicit_masks _) R1107.groups
      R1107.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1107.weights by decide +kernel]
        exact R1107.endpoints_ok) (sorted_of_strict _ R1107.strict)

theorem row1108 : RowHistogram (V2K14MovingAffine08.part10[4]) := by
  let r := V2K14MovingAffine08.part10[4]
  let s := Spectra.shape143
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1108.groups R1108.strict
  · rw [show r.sourceIndex = 1139 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1108.tape R1108.word (explicit_masks _) R1108.groups
      R1108.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1108.weights by decide +kernel]
        exact R1108.endpoints_ok) (sorted_of_strict _ R1108.strict)

theorem row1109 : RowHistogram (V2K14MovingAffine08.part10[5]) := by
  let r := V2K14MovingAffine08.part10[5]
  let s := Spectra.shape25
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1109.groups R1109.strict
  · rw [show r.sourceIndex = 1140 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1109.tape R1109.word (explicit_masks _) R1109.groups
      R1109.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1109.weights by decide +kernel]
        exact R1109.endpoints_ok) (sorted_of_strict _ R1109.strict)

theorem row1110 : RowHistogram (V2K14MovingAffine08.part10[6]) := by
  let r := V2K14MovingAffine08.part10[6]
  let s := Spectra.shape63
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1110.groups R1110.strict
  · rw [show r.sourceIndex = 1141 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1110.tape R1110.word (explicit_masks _) R1110.groups
      R1110.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1110.weights by decide +kernel]
        exact R1110.endpoints_ok) (sorted_of_strict _ R1110.strict)

theorem row1111 : RowHistogram (V2K14MovingAffine08.part10[7]) := by
  let r := V2K14MovingAffine08.part10[7]
  let s := Spectra.shape56
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1111.groups R1111.strict
  · rw [show r.sourceIndex = 1142 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1111.tape R1111.word (explicit_masks _) R1111.groups
      R1111.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1111.weights by decide +kernel]
        exact R1111.endpoints_ok) (sorted_of_strict _ R1111.strict)

theorem V2K14GroupRows138_covered : ∀ r ∈ V2K14MovingAffine08.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1104
  · exact row1105
  · exact row1106
  · exact row1107
  · exact row1108
  · exact row1109
  · exact row1110
  · exact row1111

end DistinctCycleLengths.V2K14Moving.GroupChecks
