module
public import DistinctCycleLengths.V2K14MovingAffine10
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1280
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence1281
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence1282
public import DistinctCycleLengths.V2K14GroupEvidence1283
public import DistinctCycleLengths.V2K14GroupEvidence1284
public import DistinctCycleLengths.V2K14GroupEvidence1285
public import DistinctCycleLengths.V2K14Shape14
public import DistinctCycleLengths.V2K14GroupEvidence1286
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1287
public import DistinctCycleLengths.V2K14Shape33

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1280 : RowHistogram (V2K14MovingAffine10.part0[0]) := by
  let r := V2K14MovingAffine10.part0[0]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1280.groups R1280.strict
  · rw [show r.sourceIndex = 1311 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1280.tape R1280.word (explicit_masks _) R1280.groups
      R1280.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1280.weights by decide +kernel]
        exact R1280.endpoints_ok) (sorted_of_strict _ R1280.strict)

theorem row1281 : RowHistogram (V2K14MovingAffine10.part0[1]) := by
  let r := V2K14MovingAffine10.part0[1]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1281.groups R1281.strict
  · rw [show r.sourceIndex = 1312 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1281.tape R1281.word (explicit_masks _) R1281.groups
      R1281.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1281.weights by decide +kernel]
        exact R1281.endpoints_ok) (sorted_of_strict _ R1281.strict)

theorem row1282 : RowHistogram (V2K14MovingAffine10.part0[2]) := by
  let r := V2K14MovingAffine10.part0[2]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1282.groups R1282.strict
  · rw [show r.sourceIndex = 1313 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1282.tape R1282.word (explicit_masks _) R1282.groups
      R1282.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1282.weights by decide +kernel]
        exact R1282.endpoints_ok) (sorted_of_strict _ R1282.strict)

theorem row1283 : RowHistogram (V2K14MovingAffine10.part0[3]) := by
  let r := V2K14MovingAffine10.part0[3]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1283.groups R1283.strict
  · rw [show r.sourceIndex = 1314 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1283.tape R1283.word (explicit_masks _) R1283.groups
      R1283.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1283.weights by decide +kernel]
        exact R1283.endpoints_ok) (sorted_of_strict _ R1283.strict)

theorem row1284 : RowHistogram (V2K14MovingAffine10.part0[4]) := by
  let r := V2K14MovingAffine10.part0[4]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1284.groups R1284.strict
  · rw [show r.sourceIndex = 1315 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1284.tape R1284.word (explicit_masks _) R1284.groups
      R1284.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1284.weights by decide +kernel]
        exact R1284.endpoints_ok) (sorted_of_strict _ R1284.strict)

theorem row1285 : RowHistogram (V2K14MovingAffine10.part0[5]) := by
  let r := V2K14MovingAffine10.part0[5]
  let s := Spectra.shape58
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1285.groups R1285.strict
  · rw [show r.sourceIndex = 1316 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1285.tape R1285.word (explicit_masks _) R1285.groups
      R1285.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1285.weights by decide +kernel]
        exact R1285.endpoints_ok) (sorted_of_strict _ R1285.strict)

theorem row1286 : RowHistogram (V2K14MovingAffine10.part0[6]) := by
  let r := V2K14MovingAffine10.part0[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1286.groups R1286.strict
  · rw [show r.sourceIndex = 1317 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1286.tape R1286.word (explicit_masks _) R1286.groups
      R1286.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1286.weights by decide +kernel]
        exact R1286.endpoints_ok) (sorted_of_strict _ R1286.strict)

theorem row1287 : RowHistogram (V2K14MovingAffine10.part0[7]) := by
  let r := V2K14MovingAffine10.part0[7]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1287.groups R1287.strict
  · rw [show r.sourceIndex = 1318 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1287.tape R1287.word (explicit_masks _) R1287.groups
      R1287.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1287.weights by decide +kernel]
        exact R1287.endpoints_ok) (sorted_of_strict _ R1287.strict)

theorem V2K14GroupRows160_covered : ∀ r ∈ V2K14MovingAffine10.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1280
  · exact row1281
  · exact row1282
  · exact row1283
  · exact row1284
  · exact row1285
  · exact row1286
  · exact row1287

end DistinctCycleLengths.V2K14Moving.GroupChecks
