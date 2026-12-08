module
public import DistinctCycleLengths.V2K14MovingAffine09
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1208
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1209
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1210
public import DistinctCycleLengths.V2K14GroupEvidence1211
public import DistinctCycleLengths.V2K14GroupEvidence1212
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence1213
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1214
public import DistinctCycleLengths.V2K14GroupEvidence1215

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1208 : RowHistogram (V2K14MovingAffine09.part7[0]) := by
  let r := V2K14MovingAffine09.part7[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1208.groups R1208.strict
  · rw [show r.sourceIndex = 1239 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1208.tape R1208.word (explicit_masks _) R1208.groups
      R1208.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1208.weights by decide +kernel]
        exact R1208.endpoints_ok) (sorted_of_strict _ R1208.strict)

theorem row1209 : RowHistogram (V2K14MovingAffine09.part7[1]) := by
  let r := V2K14MovingAffine09.part7[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1209.groups R1209.strict
  · rw [show r.sourceIndex = 1240 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1209.tape R1209.word (explicit_masks _) R1209.groups
      R1209.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1209.weights by decide +kernel]
        exact R1209.endpoints_ok) (sorted_of_strict _ R1209.strict)

theorem row1210 : RowHistogram (V2K14MovingAffine09.part7[2]) := by
  let r := V2K14MovingAffine09.part7[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1210.groups R1210.strict
  · rw [show r.sourceIndex = 1241 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1210.tape R1210.word (explicit_masks _) R1210.groups
      R1210.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1210.weights by decide +kernel]
        exact R1210.endpoints_ok) (sorted_of_strict _ R1210.strict)

theorem row1211 : RowHistogram (V2K14MovingAffine09.part7[3]) := by
  let r := V2K14MovingAffine09.part7[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1211.groups R1211.strict
  · rw [show r.sourceIndex = 1242 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1211.tape R1211.word (explicit_masks _) R1211.groups
      R1211.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1211.weights by decide +kernel]
        exact R1211.endpoints_ok) (sorted_of_strict _ R1211.strict)

theorem row1212 : RowHistogram (V2K14MovingAffine09.part7[4]) := by
  let r := V2K14MovingAffine09.part7[4]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1212.groups R1212.strict
  · rw [show r.sourceIndex = 1243 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1212.tape R1212.word (explicit_masks _) R1212.groups
      R1212.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1212.weights by decide +kernel]
        exact R1212.endpoints_ok) (sorted_of_strict _ R1212.strict)

theorem row1213 : RowHistogram (V2K14MovingAffine09.part7[5]) := by
  let r := V2K14MovingAffine09.part7[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1213.groups R1213.strict
  · rw [show r.sourceIndex = 1244 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1213.tape R1213.word (explicit_masks _) R1213.groups
      R1213.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1213.weights by decide +kernel]
        exact R1213.endpoints_ok) (sorted_of_strict _ R1213.strict)

theorem row1214 : RowHistogram (V2K14MovingAffine09.part7[6]) := by
  let r := V2K14MovingAffine09.part7[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1214.groups R1214.strict
  · rw [show r.sourceIndex = 1245 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1214.tape R1214.word (explicit_masks _) R1214.groups
      R1214.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1214.weights by decide +kernel]
        exact R1214.endpoints_ok) (sorted_of_strict _ R1214.strict)

theorem row1215 : RowHistogram (V2K14MovingAffine09.part7[7]) := by
  let r := V2K14MovingAffine09.part7[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1215.groups R1215.strict
  · rw [show r.sourceIndex = 1246 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1215.tape R1215.word (explicit_masks _) R1215.groups
      R1215.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1215.weights by decide +kernel]
        exact R1215.endpoints_ok) (sorted_of_strict _ R1215.strict)

theorem V2K14GroupRows151_covered : ∀ r ∈ V2K14MovingAffine09.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1208
  · exact row1209
  · exact row1210
  · exact row1211
  · exact row1212
  · exact row1213
  · exact row1214
  · exact row1215

end DistinctCycleLengths.V2K14Moving.GroupChecks
