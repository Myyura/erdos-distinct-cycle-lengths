module
public import DistinctCycleLengths.V2K14MovingAffine09
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1216
public import DistinctCycleLengths.V2K14Shape18
public import DistinctCycleLengths.V2K14GroupEvidence1217
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1218
public import DistinctCycleLengths.V2K14Shape34
public import DistinctCycleLengths.V2K14GroupEvidence1219
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1220
public import DistinctCycleLengths.V2K14GroupEvidence1221
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1222
public import DistinctCycleLengths.V2K14GroupEvidence1223

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1216 : RowHistogram (V2K14MovingAffine09.part8[0]) := by
  let r := V2K14MovingAffine09.part8[0]
  let s := Spectra.shape72
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1216.groups R1216.strict
  · rw [show r.sourceIndex = 1247 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1216.tape R1216.word (explicit_masks _) R1216.groups
      R1216.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1216.weights by decide +kernel]
        exact R1216.endpoints_ok) (sorted_of_strict _ R1216.strict)

theorem row1217 : RowHistogram (V2K14MovingAffine09.part8[1]) := by
  let r := V2K14MovingAffine09.part8[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1217.groups R1217.strict
  · rw [show r.sourceIndex = 1248 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1217.tape R1217.word (explicit_masks _) R1217.groups
      R1217.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1217.weights by decide +kernel]
        exact R1217.endpoints_ok) (sorted_of_strict _ R1217.strict)

theorem row1218 : RowHistogram (V2K14MovingAffine09.part8[2]) := by
  let r := V2K14MovingAffine09.part8[2]
  let s := Spectra.shape137
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1218.groups R1218.strict
  · rw [show r.sourceIndex = 1249 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R1218.tape R1218.word (explicit_masks _) R1218.groups
      R1218.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1218.weights by decide +kernel]
        exact R1218.endpoints_ok) (sorted_of_strict _ R1218.strict)

theorem row1219 : RowHistogram (V2K14MovingAffine09.part8[3]) := by
  let r := V2K14MovingAffine09.part8[3]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1219.groups R1219.strict
  · rw [show r.sourceIndex = 1250 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1219.tape R1219.word (explicit_masks _) R1219.groups
      R1219.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1219.weights by decide +kernel]
        exact R1219.endpoints_ok) (sorted_of_strict _ R1219.strict)

theorem row1220 : RowHistogram (V2K14MovingAffine09.part8[4]) := by
  let r := V2K14MovingAffine09.part8[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1220.groups R1220.strict
  · rw [show r.sourceIndex = 1251 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1220.tape R1220.word (explicit_masks _) R1220.groups
      R1220.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1220.weights by decide +kernel]
        exact R1220.endpoints_ok) (sorted_of_strict _ R1220.strict)

theorem row1221 : RowHistogram (V2K14MovingAffine09.part8[5]) := by
  let r := V2K14MovingAffine09.part8[5]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1221.groups R1221.strict
  · rw [show r.sourceIndex = 1252 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1221.tape R1221.word (explicit_masks _) R1221.groups
      R1221.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1221.weights by decide +kernel]
        exact R1221.endpoints_ok) (sorted_of_strict _ R1221.strict)

theorem row1222 : RowHistogram (V2K14MovingAffine09.part8[6]) := by
  let r := V2K14MovingAffine09.part8[6]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1222.groups R1222.strict
  · rw [show r.sourceIndex = 1253 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1222.tape R1222.word (explicit_masks _) R1222.groups
      R1222.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1222.weights by decide +kernel]
        exact R1222.endpoints_ok) (sorted_of_strict _ R1222.strict)

theorem row1223 : RowHistogram (V2K14MovingAffine09.part8[7]) := by
  let r := V2K14MovingAffine09.part8[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1223.groups R1223.strict
  · rw [show r.sourceIndex = 1254 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1223.tape R1223.word (explicit_masks _) R1223.groups
      R1223.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1223.weights by decide +kernel]
        exact R1223.endpoints_ok) (sorted_of_strict _ R1223.strict)

theorem V2K14GroupRows152_covered : ∀ r ∈ V2K14MovingAffine09.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1216
  · exact row1217
  · exact row1218
  · exact row1219
  · exact row1220
  · exact row1221
  · exact row1222
  · exact row1223

end DistinctCycleLengths.V2K14Moving.GroupChecks
