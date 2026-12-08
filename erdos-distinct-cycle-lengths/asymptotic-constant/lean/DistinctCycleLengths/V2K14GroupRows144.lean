module
public import DistinctCycleLengths.V2K14MovingAffine09
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1152
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence1153
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1154
public import DistinctCycleLengths.V2K14Shape11
public import DistinctCycleLengths.V2K14GroupEvidence1155
public import DistinctCycleLengths.V2K14Shape06
public import DistinctCycleLengths.V2K14GroupEvidence1156
public import DistinctCycleLengths.V2K14Shape10
public import DistinctCycleLengths.V2K14GroupEvidence1157
public import DistinctCycleLengths.V2K14Shape36
public import DistinctCycleLengths.V2K14GroupEvidence1158
public import DistinctCycleLengths.V2K14GroupEvidence1159

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1152 : RowHistogram (V2K14MovingAffine09.part0[0]) := by
  let r := V2K14MovingAffine09.part0[0]
  let s := Spectra.shape83
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1152.groups R1152.strict
  · rw [show r.sourceIndex = 1183 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1152.tape R1152.word (explicit_masks _) R1152.groups
      R1152.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1152.weights by decide +kernel]
        exact R1152.endpoints_ok) (sorted_of_strict _ R1152.strict)

theorem row1153 : RowHistogram (V2K14MovingAffine09.part0[1]) := by
  let r := V2K14MovingAffine09.part0[1]
  let s := Spectra.shape71
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1153.groups R1153.strict
  · rw [show r.sourceIndex = 1184 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1153.tape R1153.word (explicit_masks _) R1153.groups
      R1153.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1153.weights by decide +kernel]
        exact R1153.endpoints_ok) (sorted_of_strict _ R1153.strict)

theorem row1154 : RowHistogram (V2K14MovingAffine09.part0[2]) := by
  let r := V2K14MovingAffine09.part0[2]
  let s := Spectra.shape46
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1154.groups R1154.strict
  · rw [show r.sourceIndex = 1185 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1154.tape R1154.word (explicit_masks _) R1154.groups
      R1154.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1154.weights by decide +kernel]
        exact R1154.endpoints_ok) (sorted_of_strict _ R1154.strict)

theorem row1155 : RowHistogram (V2K14MovingAffine09.part0[3]) := by
  let r := V2K14MovingAffine09.part0[3]
  let s := Spectra.shape26
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1155.groups R1155.strict
  · rw [show r.sourceIndex = 1186 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1155.tape R1155.word (explicit_masks _) R1155.groups
      R1155.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1155.weights by decide +kernel]
        exact R1155.endpoints_ok) (sorted_of_strict _ R1155.strict)

theorem row1156 : RowHistogram (V2K14MovingAffine09.part0[4]) := by
  let r := V2K14MovingAffine09.part0[4]
  let s := Spectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1156.groups R1156.strict
  · rw [show r.sourceIndex = 1187 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1156.tape R1156.word (explicit_masks _) R1156.groups
      R1156.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1156.weights by decide +kernel]
        exact R1156.endpoints_ok) (sorted_of_strict _ R1156.strict)

theorem row1157 : RowHistogram (V2K14MovingAffine09.part0[5]) := by
  let r := V2K14MovingAffine09.part0[5]
  let s := Spectra.shape147
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1157.groups R1157.strict
  · rw [show r.sourceIndex = 1188 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1157.tape R1157.word (explicit_masks _) R1157.groups
      R1157.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1157.weights by decide +kernel]
        exact R1157.endpoints_ok) (sorted_of_strict _ R1157.strict)

theorem row1158 : RowHistogram (V2K14MovingAffine09.part0[6]) := by
  let r := V2K14MovingAffine09.part0[6]
  let s := Spectra.shape147
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1158.groups R1158.strict
  · rw [show r.sourceIndex = 1189 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1158.tape R1158.word (explicit_masks _) R1158.groups
      R1158.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1158.weights by decide +kernel]
        exact R1158.endpoints_ok) (sorted_of_strict _ R1158.strict)

theorem row1159 : RowHistogram (V2K14MovingAffine09.part0[7]) := by
  let r := V2K14MovingAffine09.part0[7]
  let s := Spectra.shape147
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1159.groups R1159.strict
  · rw [show r.sourceIndex = 1190 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1159.tape R1159.word (explicit_masks _) R1159.groups
      R1159.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1159.weights by decide +kernel]
        exact R1159.endpoints_ok) (sorted_of_strict _ R1159.strict)

theorem V2K14GroupRows144_covered : ∀ r ∈ V2K14MovingAffine09.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1152
  · exact row1153
  · exact row1154
  · exact row1155
  · exact row1156
  · exact row1157
  · exact row1158
  · exact row1159

end DistinctCycleLengths.V2K14Moving.GroupChecks
