module
public import DistinctCycleLengths.V2K14MovingAffine10
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1312
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1313
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1314
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1315
public import DistinctCycleLengths.V2K14GroupEvidence1316
public import DistinctCycleLengths.V2K14Shape18
public import DistinctCycleLengths.V2K14GroupEvidence1317
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1318
public import DistinctCycleLengths.V2K14Shape23
public import DistinctCycleLengths.V2K14GroupEvidence1319

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1312 : RowHistogram (V2K14MovingAffine10.part4[0]) := by
  let r := V2K14MovingAffine10.part4[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1312.groups R1312.strict
  · rw [show r.sourceIndex = 1343 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1312.tape R1312.word (explicit_masks _) R1312.groups
      R1312.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1312.weights by decide +kernel]
        exact R1312.endpoints_ok) (sorted_of_strict _ R1312.strict)

theorem row1313 : RowHistogram (V2K14MovingAffine10.part4[1]) := by
  let r := V2K14MovingAffine10.part4[1]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1313.groups R1313.strict
  · rw [show r.sourceIndex = 1344 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1313.tape R1313.word (explicit_masks _) R1313.groups
      R1313.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1313.weights by decide +kernel]
        exact R1313.endpoints_ok) (sorted_of_strict _ R1313.strict)

theorem row1314 : RowHistogram (V2K14MovingAffine10.part4[2]) := by
  let r := V2K14MovingAffine10.part4[2]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1314.groups R1314.strict
  · rw [show r.sourceIndex = 1345 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1314.tape R1314.word (explicit_masks _) R1314.groups
      R1314.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1314.weights by decide +kernel]
        exact R1314.endpoints_ok) (sorted_of_strict _ R1314.strict)

theorem row1315 : RowHistogram (V2K14MovingAffine10.part4[3]) := by
  let r := V2K14MovingAffine10.part4[3]
  let s := Spectra.shape48
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1315.groups R1315.strict
  · rw [show r.sourceIndex = 1346 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1315.tape R1315.word (explicit_masks _) R1315.groups
      R1315.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1315.weights by decide +kernel]
        exact R1315.endpoints_ok) (sorted_of_strict _ R1315.strict)

theorem row1316 : RowHistogram (V2K14MovingAffine10.part4[4]) := by
  let r := V2K14MovingAffine10.part4[4]
  let s := Spectra.shape73
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1316.groups R1316.strict
  · rw [show r.sourceIndex = 1347 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1316.tape R1316.word (explicit_masks _) R1316.groups
      R1316.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1316.weights by decide +kernel]
        exact R1316.endpoints_ok) (sorted_of_strict _ R1316.strict)

theorem row1317 : RowHistogram (V2K14MovingAffine10.part4[5]) := by
  let r := V2K14MovingAffine10.part4[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1317.groups R1317.strict
  · rw [show r.sourceIndex = 1348 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1317.tape R1317.word (explicit_masks _) R1317.groups
      R1317.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1317.weights by decide +kernel]
        exact R1317.endpoints_ok) (sorted_of_strict _ R1317.strict)

theorem row1318 : RowHistogram (V2K14MovingAffine10.part4[6]) := by
  let r := V2K14MovingAffine10.part4[6]
  let s := Spectra.shape92
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1318.groups R1318.strict
  · rw [show r.sourceIndex = 1349 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1318.tape R1318.word (explicit_masks _) R1318.groups
      R1318.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1318.weights by decide +kernel]
        exact R1318.endpoints_ok) (sorted_of_strict _ R1318.strict)

theorem row1319 : RowHistogram (V2K14MovingAffine10.part4[7]) := by
  let r := V2K14MovingAffine10.part4[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1319.groups R1319.strict
  · rw [show r.sourceIndex = 1350 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1319.tape R1319.word (explicit_masks _) R1319.groups
      R1319.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1319.weights by decide +kernel]
        exact R1319.endpoints_ok) (sorted_of_strict _ R1319.strict)

theorem V2K14GroupRows164_covered : ∀ r ∈ V2K14MovingAffine10.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1312
  · exact row1313
  · exact row1314
  · exact row1315
  · exact row1316
  · exact row1317
  · exact row1318
  · exact row1319

end DistinctCycleLengths.V2K14Moving.GroupChecks
