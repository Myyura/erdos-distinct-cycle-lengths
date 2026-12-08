module
public import DistinctCycleLengths.V2K14MovingAffine10
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1368
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1369
public import DistinctCycleLengths.V2K14Shape15
public import DistinctCycleLengths.V2K14GroupEvidence1370
public import DistinctCycleLengths.V2K14Shape19
public import DistinctCycleLengths.V2K14GroupEvidence1371
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence1372
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1373
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1374
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1375

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1368 : RowHistogram (V2K14MovingAffine10.part11[0]) := by
  let r := V2K14MovingAffine10.part11[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1368.groups R1368.strict
  · rw [show r.sourceIndex = 1399 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1368.tape R1368.word (explicit_masks _) R1368.groups
      R1368.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1368.weights by decide +kernel]
        exact R1368.endpoints_ok) (sorted_of_strict _ R1368.strict)

theorem row1369 : RowHistogram (V2K14MovingAffine10.part11[1]) := by
  let r := V2K14MovingAffine10.part11[1]
  let s := Spectra.shape60
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1369.groups R1369.strict
  · rw [show r.sourceIndex = 1400 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1369.tape R1369.word (explicit_masks _) R1369.groups
      R1369.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1369.weights by decide +kernel]
        exact R1369.endpoints_ok) (sorted_of_strict _ R1369.strict)

theorem row1370 : RowHistogram (V2K14MovingAffine10.part11[2]) := by
  let r := V2K14MovingAffine10.part11[2]
  let s := Spectra.shape76
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1370.groups R1370.strict
  · rw [show r.sourceIndex = 1401 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1370.tape R1370.word (explicit_masks _) R1370.groups
      R1370.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1370.weights by decide +kernel]
        exact R1370.endpoints_ok) (sorted_of_strict _ R1370.strict)

theorem row1371 : RowHistogram (V2K14MovingAffine10.part11[3]) := by
  let r := V2K14MovingAffine10.part11[3]
  let s := Spectra.shape80
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1371.groups R1371.strict
  · rw [show r.sourceIndex = 1402 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1371.tape R1371.word (explicit_masks _) R1371.groups
      R1371.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1371.weights by decide +kernel]
        exact R1371.endpoints_ok) (sorted_of_strict _ R1371.strict)

theorem row1372 : RowHistogram (V2K14MovingAffine10.part11[4]) := by
  let r := V2K14MovingAffine10.part11[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1372.groups R1372.strict
  · rw [show r.sourceIndex = 1403 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1372.tape R1372.word (explicit_masks _) R1372.groups
      R1372.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1372.weights by decide +kernel]
        exact R1372.endpoints_ok) (sorted_of_strict _ R1372.strict)

theorem row1373 : RowHistogram (V2K14MovingAffine10.part11[5]) := by
  let r := V2K14MovingAffine10.part11[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1373.groups R1373.strict
  · rw [show r.sourceIndex = 1404 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1373.tape R1373.word (explicit_masks _) R1373.groups
      R1373.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1373.weights by decide +kernel]
        exact R1373.endpoints_ok) (sorted_of_strict _ R1373.strict)

theorem row1374 : RowHistogram (V2K14MovingAffine10.part11[6]) := by
  let r := V2K14MovingAffine10.part11[6]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1374.groups R1374.strict
  · rw [show r.sourceIndex = 1405 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1374.tape R1374.word (explicit_masks _) R1374.groups
      R1374.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1374.weights by decide +kernel]
        exact R1374.endpoints_ok) (sorted_of_strict _ R1374.strict)

theorem row1375 : RowHistogram (V2K14MovingAffine10.part11[7]) := by
  let r := V2K14MovingAffine10.part11[7]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1375.groups R1375.strict
  · rw [show r.sourceIndex = 1406 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1375.tape R1375.word (explicit_masks _) R1375.groups
      R1375.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1375.weights by decide +kernel]
        exact R1375.endpoints_ok) (sorted_of_strict _ R1375.strict)

theorem V2K14GroupRows171_covered : ∀ r ∈ V2K14MovingAffine10.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1368
  · exact row1369
  · exact row1370
  · exact row1371
  · exact row1372
  · exact row1373
  · exact row1374
  · exact row1375

end DistinctCycleLengths.V2K14Moving.GroupChecks
