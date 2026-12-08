module
public import DistinctCycleLengths.V2K14MovingAffine09
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1248
public import DistinctCycleLengths.V2K14Shape35
public import DistinctCycleLengths.V2K14GroupEvidence1249
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1250
public import DistinctCycleLengths.V2K14Shape11
public import DistinctCycleLengths.V2K14GroupEvidence1251
public import DistinctCycleLengths.V2K14GroupEvidence1252
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence1253
public import DistinctCycleLengths.V2K14GroupEvidence1254
public import DistinctCycleLengths.V2K14Shape36
public import DistinctCycleLengths.V2K14GroupEvidence1255
public import DistinctCycleLengths.V2K14Shape26

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1248 : RowHistogram (V2K14MovingAffine09.part12[0]) := by
  let r := V2K14MovingAffine09.part12[0]
  let s := Spectra.shape143
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1248.groups R1248.strict
  · rw [show r.sourceIndex = 1279 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1248.tape R1248.word (explicit_masks _) R1248.groups
      R1248.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1248.weights by decide +kernel]
        exact R1248.endpoints_ok) (sorted_of_strict _ R1248.strict)

theorem row1249 : RowHistogram (V2K14MovingAffine09.part12[1]) := by
  let r := V2K14MovingAffine09.part12[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1249.groups R1249.strict
  · rw [show r.sourceIndex = 1280 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1249.tape R1249.word (explicit_masks _) R1249.groups
      R1249.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1249.weights by decide +kernel]
        exact R1249.endpoints_ok) (sorted_of_strict _ R1249.strict)

theorem row1250 : RowHistogram (V2K14MovingAffine09.part12[2]) := by
  let r := V2K14MovingAffine09.part12[2]
  let s := Spectra.shape45
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1250.groups R1250.strict
  · rw [show r.sourceIndex = 1281 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1250.tape R1250.word (explicit_masks _) R1250.groups
      R1250.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1250.weights by decide +kernel]
        exact R1250.endpoints_ok) (sorted_of_strict _ R1250.strict)

theorem row1251 : RowHistogram (V2K14MovingAffine09.part12[3]) := by
  let r := V2K14MovingAffine09.part12[3]
  let s := Spectra.shape45
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1251.groups R1251.strict
  · rw [show r.sourceIndex = 1282 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1251.tape R1251.word (explicit_masks _) R1251.groups
      R1251.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1251.weights by decide +kernel]
        exact R1251.endpoints_ok) (sorted_of_strict _ R1251.strict)

theorem row1252 : RowHistogram (V2K14MovingAffine09.part12[4]) := by
  let r := V2K14MovingAffine09.part12[4]
  let s := Spectra.shape83
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1252.groups R1252.strict
  · rw [show r.sourceIndex = 1283 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1252.tape R1252.word (explicit_masks _) R1252.groups
      R1252.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1252.weights by decide +kernel]
        exact R1252.endpoints_ok) (sorted_of_strict _ R1252.strict)

theorem row1253 : RowHistogram (V2K14MovingAffine09.part12[5]) := by
  let r := V2K14MovingAffine09.part12[5]
  let s := Spectra.shape83
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1253.groups R1253.strict
  · rw [show r.sourceIndex = 1284 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1253.tape R1253.word (explicit_masks _) R1253.groups
      R1253.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1253.weights by decide +kernel]
        exact R1253.endpoints_ok) (sorted_of_strict _ R1253.strict)

theorem row1254 : RowHistogram (V2K14MovingAffine09.part12[6]) := by
  let r := V2K14MovingAffine09.part12[6]
  let s := Spectra.shape145
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1254.groups R1254.strict
  · rw [show r.sourceIndex = 1285 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1254.tape R1254.word (explicit_masks _) R1254.groups
      R1254.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1254.weights by decide +kernel]
        exact R1254.endpoints_ok) (sorted_of_strict _ R1254.strict)

theorem row1255 : RowHistogram (V2K14MovingAffine09.part12[7]) := by
  let r := V2K14MovingAffine09.part12[7]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1255.groups R1255.strict
  · rw [show r.sourceIndex = 1286 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1255.tape R1255.word (explicit_masks _) R1255.groups
      R1255.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1255.weights by decide +kernel]
        exact R1255.endpoints_ok) (sorted_of_strict _ R1255.strict)

theorem V2K14GroupRows156_covered : ∀ r ∈ V2K14MovingAffine09.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1248
  · exact row1249
  · exact row1250
  · exact row1251
  · exact row1252
  · exact row1253
  · exact row1254
  · exact row1255

end DistinctCycleLengths.V2K14Moving.GroupChecks
