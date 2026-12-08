module
public import DistinctCycleLengths.V2K14MovingAffine08
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1080
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1081
public import DistinctCycleLengths.V2K14GroupEvidence1082
public import DistinctCycleLengths.V2K14GroupEvidence1083
public import DistinctCycleLengths.V2K14GroupEvidence1084
public import DistinctCycleLengths.V2K14GroupEvidence1085
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1086
public import DistinctCycleLengths.V2K14GroupEvidence1087

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1080 : RowHistogram (V2K14MovingAffine08.part7[0]) := by
  let r := V2K14MovingAffine08.part7[0]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1080.groups R1080.strict
  · rw [show r.sourceIndex = 1111 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1080.tape R1080.word (explicit_masks _) R1080.groups
      R1080.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1080.weights by decide +kernel]
        exact R1080.endpoints_ok) (sorted_of_strict _ R1080.strict)

theorem row1081 : RowHistogram (V2K14MovingAffine08.part7[1]) := by
  let r := V2K14MovingAffine08.part7[1]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1081.groups R1081.strict
  · rw [show r.sourceIndex = 1112 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1081.tape R1081.word (explicit_masks _) R1081.groups
      R1081.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1081.weights by decide +kernel]
        exact R1081.endpoints_ok) (sorted_of_strict _ R1081.strict)

theorem row1082 : RowHistogram (V2K14MovingAffine08.part7[2]) := by
  let r := V2K14MovingAffine08.part7[2]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1082.groups R1082.strict
  · rw [show r.sourceIndex = 1113 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1082.tape R1082.word (explicit_masks _) R1082.groups
      R1082.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1082.weights by decide +kernel]
        exact R1082.endpoints_ok) (sorted_of_strict _ R1082.strict)

theorem row1083 : RowHistogram (V2K14MovingAffine08.part7[3]) := by
  let r := V2K14MovingAffine08.part7[3]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1083.groups R1083.strict
  · rw [show r.sourceIndex = 1114 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1083.tape R1083.word (explicit_masks _) R1083.groups
      R1083.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1083.weights by decide +kernel]
        exact R1083.endpoints_ok) (sorted_of_strict _ R1083.strict)

theorem row1084 : RowHistogram (V2K14MovingAffine08.part7[4]) := by
  let r := V2K14MovingAffine08.part7[4]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1084.groups R1084.strict
  · rw [show r.sourceIndex = 1115 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1084.tape R1084.word (explicit_masks _) R1084.groups
      R1084.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1084.weights by decide +kernel]
        exact R1084.endpoints_ok) (sorted_of_strict _ R1084.strict)

theorem row1085 : RowHistogram (V2K14MovingAffine08.part7[5]) := by
  let r := V2K14MovingAffine08.part7[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1085.groups R1085.strict
  · rw [show r.sourceIndex = 1116 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1085.tape R1085.word (explicit_masks _) R1085.groups
      R1085.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1085.weights by decide +kernel]
        exact R1085.endpoints_ok) (sorted_of_strict _ R1085.strict)

theorem row1086 : RowHistogram (V2K14MovingAffine08.part7[6]) := by
  let r := V2K14MovingAffine08.part7[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1086.groups R1086.strict
  · rw [show r.sourceIndex = 1117 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1086.tape R1086.word (explicit_masks _) R1086.groups
      R1086.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1086.weights by decide +kernel]
        exact R1086.endpoints_ok) (sorted_of_strict _ R1086.strict)

theorem row1087 : RowHistogram (V2K14MovingAffine08.part7[7]) := by
  let r := V2K14MovingAffine08.part7[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1087.groups R1087.strict
  · rw [show r.sourceIndex = 1118 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1087.tape R1087.word (explicit_masks _) R1087.groups
      R1087.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1087.weights by decide +kernel]
        exact R1087.endpoints_ok) (sorted_of_strict _ R1087.strict)

theorem V2K14GroupRows135_covered : ∀ r ∈ V2K14MovingAffine08.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1080
  · exact row1081
  · exact row1082
  · exact row1083
  · exact row1084
  · exact row1085
  · exact row1086
  · exact row1087

end DistinctCycleLengths.V2K14Moving.GroupChecks
