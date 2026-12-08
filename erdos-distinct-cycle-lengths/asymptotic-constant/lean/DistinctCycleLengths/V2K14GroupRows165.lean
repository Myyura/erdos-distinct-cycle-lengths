module
public import DistinctCycleLengths.V2K14MovingAffine10
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1320
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1321
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1322
public import DistinctCycleLengths.V2K14Shape09
public import DistinctCycleLengths.V2K14GroupEvidence1323
public import DistinctCycleLengths.V2K14GroupEvidence1324
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1325
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence1326
public import DistinctCycleLengths.V2K14GroupEvidence1327
public import DistinctCycleLengths.V2K14Shape20

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1320 : RowHistogram (V2K14MovingAffine10.part5[0]) := by
  let r := V2K14MovingAffine10.part5[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1320.groups R1320.strict
  · rw [show r.sourceIndex = 1351 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1320.tape R1320.word (explicit_masks _) R1320.groups
      R1320.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1320.weights by decide +kernel]
        exact R1320.endpoints_ok) (sorted_of_strict _ R1320.strict)

theorem row1321 : RowHistogram (V2K14MovingAffine10.part5[1]) := by
  let r := V2K14MovingAffine10.part5[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1321.groups R1321.strict
  · rw [show r.sourceIndex = 1352 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1321.tape R1321.word (explicit_masks _) R1321.groups
      R1321.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1321.weights by decide +kernel]
        exact R1321.endpoints_ok) (sorted_of_strict _ R1321.strict)

theorem row1322 : RowHistogram (V2K14MovingAffine10.part5[2]) := by
  let r := V2K14MovingAffine10.part5[2]
  let s := Spectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1322.groups R1322.strict
  · rw [show r.sourceIndex = 1353 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1322.tape R1322.word (explicit_masks _) R1322.groups
      R1322.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1322.weights by decide +kernel]
        exact R1322.endpoints_ok) (sorted_of_strict _ R1322.strict)

theorem row1323 : RowHistogram (V2K14MovingAffine10.part5[3]) := by
  let r := V2K14MovingAffine10.part5[3]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1323.groups R1323.strict
  · rw [show r.sourceIndex = 1354 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1323.tape R1323.word (explicit_masks _) R1323.groups
      R1323.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1323.weights by decide +kernel]
        exact R1323.endpoints_ok) (sorted_of_strict _ R1323.strict)

theorem row1324 : RowHistogram (V2K14MovingAffine10.part5[4]) := by
  let r := V2K14MovingAffine10.part5[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1324.groups R1324.strict
  · rw [show r.sourceIndex = 1355 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1324.tape R1324.word (explicit_masks _) R1324.groups
      R1324.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1324.weights by decide +kernel]
        exact R1324.endpoints_ok) (sorted_of_strict _ R1324.strict)

theorem row1325 : RowHistogram (V2K14MovingAffine10.part5[5]) := by
  let r := V2K14MovingAffine10.part5[5]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1325.groups R1325.strict
  · rw [show r.sourceIndex = 1356 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1325.tape R1325.word (explicit_masks _) R1325.groups
      R1325.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1325.weights by decide +kernel]
        exact R1325.endpoints_ok) (sorted_of_strict _ R1325.strict)

theorem row1326 : RowHistogram (V2K14MovingAffine10.part5[6]) := by
  let r := V2K14MovingAffine10.part5[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1326.groups R1326.strict
  · rw [show r.sourceIndex = 1357 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1326.tape R1326.word (explicit_masks _) R1326.groups
      R1326.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1326.weights by decide +kernel]
        exact R1326.endpoints_ok) (sorted_of_strict _ R1326.strict)

theorem row1327 : RowHistogram (V2K14MovingAffine10.part5[7]) := by
  let r := V2K14MovingAffine10.part5[7]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1327.groups R1327.strict
  · rw [show r.sourceIndex = 1358 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1327.tape R1327.word (explicit_masks _) R1327.groups
      R1327.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1327.weights by decide +kernel]
        exact R1327.endpoints_ok) (sorted_of_strict _ R1327.strict)

theorem V2K14GroupRows165_covered : ∀ r ∈ V2K14MovingAffine10.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1320
  · exact row1321
  · exact row1322
  · exact row1323
  · exact row1324
  · exact row1325
  · exact row1326
  · exact row1327

end DistinctCycleLengths.V2K14Moving.GroupChecks
