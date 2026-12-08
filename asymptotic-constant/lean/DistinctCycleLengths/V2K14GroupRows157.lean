module
public import DistinctCycleLengths.V2K14MovingAffine09
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1256
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence1257
public import DistinctCycleLengths.V2K14Shape15
public import DistinctCycleLengths.V2K14GroupEvidence1258
public import DistinctCycleLengths.V2K14GroupEvidence1259
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence1260
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence1261
public import DistinctCycleLengths.V2K14Shape38
public import DistinctCycleLengths.V2K14GroupEvidence1262
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1263

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1256 : RowHistogram (V2K14MovingAffine09.part13[0]) := by
  let r := V2K14MovingAffine09.part13[0]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1256.groups R1256.strict
  · rw [show r.sourceIndex = 1287 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1256.tape R1256.word (explicit_masks _) R1256.groups
      R1256.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1256.weights by decide +kernel]
        exact R1256.endpoints_ok) (sorted_of_strict _ R1256.strict)

theorem row1257 : RowHistogram (V2K14MovingAffine09.part13[1]) := by
  let r := V2K14MovingAffine09.part13[1]
  let s := Spectra.shape63
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1257.groups R1257.strict
  · rw [show r.sourceIndex = 1288 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1257.tape R1257.word (explicit_masks _) R1257.groups
      R1257.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1257.weights by decide +kernel]
        exact R1257.endpoints_ok) (sorted_of_strict _ R1257.strict)

theorem row1258 : RowHistogram (V2K14MovingAffine09.part13[2]) := by
  let r := V2K14MovingAffine09.part13[2]
  let s := Spectra.shape63
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1258.groups R1258.strict
  · rw [show r.sourceIndex = 1289 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1258.tape R1258.word (explicit_masks _) R1258.groups
      R1258.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1258.weights by decide +kernel]
        exact R1258.endpoints_ok) (sorted_of_strict _ R1258.strict)

theorem row1259 : RowHistogram (V2K14MovingAffine09.part13[3]) := by
  let r := V2K14MovingAffine09.part13[3]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1259.groups R1259.strict
  · rw [show r.sourceIndex = 1290 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R1259.tape R1259.word (explicit_masks _) R1259.groups
      R1259.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1259.weights by decide +kernel]
        exact R1259.endpoints_ok) (sorted_of_strict _ R1259.strict)

theorem row1260 : RowHistogram (V2K14MovingAffine09.part13[4]) := by
  let r := V2K14MovingAffine09.part13[4]
  let s := Spectra.shape99
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1260.groups R1260.strict
  · rw [show r.sourceIndex = 1291 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1260.tape R1260.word (explicit_masks _) R1260.groups
      R1260.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1260.weights by decide +kernel]
        exact R1260.endpoints_ok) (sorted_of_strict _ R1260.strict)

theorem row1261 : RowHistogram (V2K14MovingAffine09.part13[5]) := by
  let r := V2K14MovingAffine09.part13[5]
  let s := Spectra.shape153
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1261.groups R1261.strict
  · rw [show r.sourceIndex = 1292 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1261.tape R1261.word (explicit_masks _) R1261.groups
      R1261.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1261.weights by decide +kernel]
        exact R1261.endpoints_ok) (sorted_of_strict _ R1261.strict)

theorem row1262 : RowHistogram (V2K14MovingAffine09.part13[6]) := by
  let r := V2K14MovingAffine09.part13[6]
  let s := Spectra.shape70
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1262.groups R1262.strict
  · rw [show r.sourceIndex = 1293 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1262.tape R1262.word (explicit_masks _) R1262.groups
      R1262.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1262.weights by decide +kernel]
        exact R1262.endpoints_ok) (sorted_of_strict _ R1262.strict)

theorem row1263 : RowHistogram (V2K14MovingAffine09.part13[7]) := by
  let r := V2K14MovingAffine09.part13[7]
  let s := Spectra.shape70
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1263.groups R1263.strict
  · rw [show r.sourceIndex = 1294 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1263.tape R1263.word (explicit_masks _) R1263.groups
      R1263.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1263.weights by decide +kernel]
        exact R1263.endpoints_ok) (sorted_of_strict _ R1263.strict)

theorem V2K14GroupRows157_covered : ∀ r ∈ V2K14MovingAffine09.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1256
  · exact row1257
  · exact row1258
  · exact row1259
  · exact row1260
  · exact row1261
  · exact row1262
  · exact row1263

end DistinctCycleLengths.V2K14Moving.GroupChecks
