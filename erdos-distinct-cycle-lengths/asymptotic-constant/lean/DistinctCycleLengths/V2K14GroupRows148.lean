module
public import DistinctCycleLengths.V2K14MovingAffine09
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1184
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1185
public import DistinctCycleLengths.V2K14GroupEvidence1186
public import DistinctCycleLengths.V2K14Shape16
public import DistinctCycleLengths.V2K14GroupEvidence1187
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1188
public import DistinctCycleLengths.V2K14GroupEvidence1189
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1190
public import DistinctCycleLengths.V2K14GroupEvidence1191
public import DistinctCycleLengths.V2K14Shape22

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1184 : RowHistogram (V2K14MovingAffine09.part4[0]) := by
  let r := V2K14MovingAffine09.part4[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1184.groups R1184.strict
  · rw [show r.sourceIndex = 1215 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1184.tape R1184.word (explicit_masks _) R1184.groups
      R1184.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1184.weights by decide +kernel]
        exact R1184.endpoints_ok) (sorted_of_strict _ R1184.strict)

theorem row1185 : RowHistogram (V2K14MovingAffine09.part4[1]) := by
  let r := V2K14MovingAffine09.part4[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1185.groups R1185.strict
  · rw [show r.sourceIndex = 1216 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1185.tape R1185.word (explicit_masks _) R1185.groups
      R1185.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1185.weights by decide +kernel]
        exact R1185.endpoints_ok) (sorted_of_strict _ R1185.strict)

theorem row1186 : RowHistogram (V2K14MovingAffine09.part4[2]) := by
  let r := V2K14MovingAffine09.part4[2]
  let s := Spectra.shape64
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1186.groups R1186.strict
  · rw [show r.sourceIndex = 1217 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1186.tape R1186.word (explicit_masks _) R1186.groups
      R1186.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1186.weights by decide +kernel]
        exact R1186.endpoints_ok) (sorted_of_strict _ R1186.strict)

theorem row1187 : RowHistogram (V2K14MovingAffine09.part4[3]) := by
  let r := V2K14MovingAffine09.part4[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1187.groups R1187.strict
  · rw [show r.sourceIndex = 1218 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1187.tape R1187.word (explicit_masks _) R1187.groups
      R1187.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1187.weights by decide +kernel]
        exact R1187.endpoints_ok) (sorted_of_strict _ R1187.strict)

theorem row1188 : RowHistogram (V2K14MovingAffine09.part4[4]) := by
  let r := V2K14MovingAffine09.part4[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1188.groups R1188.strict
  · rw [show r.sourceIndex = 1219 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1188.tape R1188.word (explicit_masks _) R1188.groups
      R1188.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1188.weights by decide +kernel]
        exact R1188.endpoints_ok) (sorted_of_strict _ R1188.strict)

theorem row1189 : RowHistogram (V2K14MovingAffine09.part4[5]) := by
  let r := V2K14MovingAffine09.part4[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1189.groups R1189.strict
  · rw [show r.sourceIndex = 1220 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1189.tape R1189.word (explicit_masks _) R1189.groups
      R1189.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1189.weights by decide +kernel]
        exact R1189.endpoints_ok) (sorted_of_strict _ R1189.strict)

theorem row1190 : RowHistogram (V2K14MovingAffine09.part4[6]) := by
  let r := V2K14MovingAffine09.part4[6]
  let s := Spectra.shape66
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1190.groups R1190.strict
  · rw [show r.sourceIndex = 1221 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1190.tape R1190.word (explicit_masks _) R1190.groups
      R1190.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1190.weights by decide +kernel]
        exact R1190.endpoints_ok) (sorted_of_strict _ R1190.strict)

theorem row1191 : RowHistogram (V2K14MovingAffine09.part4[7]) := by
  let r := V2K14MovingAffine09.part4[7]
  let s := Spectra.shape90
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1191.groups R1191.strict
  · rw [show r.sourceIndex = 1222 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1191.tape R1191.word (explicit_masks _) R1191.groups
      R1191.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1191.weights by decide +kernel]
        exact R1191.endpoints_ok) (sorted_of_strict _ R1191.strict)

theorem V2K14GroupRows148_covered : ∀ r ∈ V2K14MovingAffine09.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1184
  · exact row1185
  · exact row1186
  · exact row1187
  · exact row1188
  · exact row1189
  · exact row1190
  · exact row1191

end DistinctCycleLengths.V2K14Moving.GroupChecks
