module
public import DistinctCycleLengths.V2K14MovingAffine09
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1176
public import DistinctCycleLengths.V2K14Shape40
public import DistinctCycleLengths.V2K14GroupEvidence1177
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence1178
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1179
public import DistinctCycleLengths.V2K14GroupEvidence1180
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1181
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1182
public import DistinctCycleLengths.V2K14GroupEvidence1183

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1176 : RowHistogram (V2K14MovingAffine09.part3[0]) := by
  let r := V2K14MovingAffine09.part3[0]
  let s := Spectra.shape161
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1176.groups R1176.strict
  · rw [show r.sourceIndex = 1207 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R1176.tape R1176.word (explicit_masks _) R1176.groups
      R1176.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1176.weights by decide +kernel]
        exact R1176.endpoints_ok) (sorted_of_strict _ R1176.strict)

theorem row1177 : RowHistogram (V2K14MovingAffine09.part3[1]) := by
  let r := V2K14MovingAffine09.part3[1]
  let s := Spectra.shape107
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1177.groups R1177.strict
  · rw [show r.sourceIndex = 1208 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1177.tape R1177.word (explicit_masks _) R1177.groups
      R1177.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1177.weights by decide +kernel]
        exact R1177.endpoints_ok) (sorted_of_strict _ R1177.strict)

theorem row1178 : RowHistogram (V2K14MovingAffine09.part3[2]) := by
  let r := V2K14MovingAffine09.part3[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1178.groups R1178.strict
  · rw [show r.sourceIndex = 1209 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1178.tape R1178.word (explicit_masks _) R1178.groups
      R1178.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1178.weights by decide +kernel]
        exact R1178.endpoints_ok) (sorted_of_strict _ R1178.strict)

theorem row1179 : RowHistogram (V2K14MovingAffine09.part3[3]) := by
  let r := V2K14MovingAffine09.part3[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1179.groups R1179.strict
  · rw [show r.sourceIndex = 1210 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1179.tape R1179.word (explicit_masks _) R1179.groups
      R1179.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1179.weights by decide +kernel]
        exact R1179.endpoints_ok) (sorted_of_strict _ R1179.strict)

theorem row1180 : RowHistogram (V2K14MovingAffine09.part3[4]) := by
  let r := V2K14MovingAffine09.part3[4]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1180.groups R1180.strict
  · rw [show r.sourceIndex = 1211 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1180.tape R1180.word (explicit_masks _) R1180.groups
      R1180.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1180.weights by decide +kernel]
        exact R1180.endpoints_ok) (sorted_of_strict _ R1180.strict)

theorem row1181 : RowHistogram (V2K14MovingAffine09.part3[5]) := by
  let r := V2K14MovingAffine09.part3[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1181.groups R1181.strict
  · rw [show r.sourceIndex = 1212 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1181.tape R1181.word (explicit_masks _) R1181.groups
      R1181.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1181.weights by decide +kernel]
        exact R1181.endpoints_ok) (sorted_of_strict _ R1181.strict)

theorem row1182 : RowHistogram (V2K14MovingAffine09.part3[6]) := by
  let r := V2K14MovingAffine09.part3[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1182.groups R1182.strict
  · rw [show r.sourceIndex = 1213 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1182.tape R1182.word (explicit_masks _) R1182.groups
      R1182.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1182.weights by decide +kernel]
        exact R1182.endpoints_ok) (sorted_of_strict _ R1182.strict)

theorem row1183 : RowHistogram (V2K14MovingAffine09.part3[7]) := by
  let r := V2K14MovingAffine09.part3[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1183.groups R1183.strict
  · rw [show r.sourceIndex = 1214 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1183.tape R1183.word (explicit_masks _) R1183.groups
      R1183.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1183.weights by decide +kernel]
        exact R1183.endpoints_ok) (sorted_of_strict _ R1183.strict)

theorem V2K14GroupRows147_covered : ∀ r ∈ V2K14MovingAffine09.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1176
  · exact row1177
  · exact row1178
  · exact row1179
  · exact row1180
  · exact row1181
  · exact row1182
  · exact row1183

end DistinctCycleLengths.V2K14Moving.GroupChecks
