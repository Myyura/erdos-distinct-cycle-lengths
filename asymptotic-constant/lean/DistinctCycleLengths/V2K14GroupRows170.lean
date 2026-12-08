module
public import DistinctCycleLengths.V2K14MovingAffine10
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1360
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1361
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1362
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1363
public import DistinctCycleLengths.V2K14Shape18
public import DistinctCycleLengths.V2K14GroupEvidence1364
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1365
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1366
public import DistinctCycleLengths.V2K14GroupEvidence1367
public import DistinctCycleLengths.V2K14Shape01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1360 : RowHistogram (V2K14MovingAffine10.part10[0]) := by
  let r := V2K14MovingAffine10.part10[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1360.groups R1360.strict
  · rw [show r.sourceIndex = 1391 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1360.tape R1360.word (explicit_masks _) R1360.groups
      R1360.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1360.weights by decide +kernel]
        exact R1360.endpoints_ok) (sorted_of_strict _ R1360.strict)

theorem row1361 : RowHistogram (V2K14MovingAffine10.part10[1]) := by
  let r := V2K14MovingAffine10.part10[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1361.groups R1361.strict
  · rw [show r.sourceIndex = 1392 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1361.tape R1361.word (explicit_masks _) R1361.groups
      R1361.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1361.weights by decide +kernel]
        exact R1361.endpoints_ok) (sorted_of_strict _ R1361.strict)

theorem row1362 : RowHistogram (V2K14MovingAffine10.part10[2]) := by
  let r := V2K14MovingAffine10.part10[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1362.groups R1362.strict
  · rw [show r.sourceIndex = 1393 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1362.tape R1362.word (explicit_masks _) R1362.groups
      R1362.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1362.weights by decide +kernel]
        exact R1362.endpoints_ok) (sorted_of_strict _ R1362.strict)

theorem row1363 : RowHistogram (V2K14MovingAffine10.part10[3]) := by
  let r := V2K14MovingAffine10.part10[3]
  let s := Spectra.shape75
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1363.groups R1363.strict
  · rw [show r.sourceIndex = 1394 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1363.tape R1363.word (explicit_masks _) R1363.groups
      R1363.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1363.weights by decide +kernel]
        exact R1363.endpoints_ok) (sorted_of_strict _ R1363.strict)

theorem row1364 : RowHistogram (V2K14MovingAffine10.part10[4]) := by
  let r := V2K14MovingAffine10.part10[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1364.groups R1364.strict
  · rw [show r.sourceIndex = 1395 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1364.tape R1364.word (explicit_masks _) R1364.groups
      R1364.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1364.weights by decide +kernel]
        exact R1364.endpoints_ok) (sorted_of_strict _ R1364.strict)

theorem row1365 : RowHistogram (V2K14MovingAffine10.part10[5]) := by
  let r := V2K14MovingAffine10.part10[5]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1365.groups R1365.strict
  · rw [show r.sourceIndex = 1396 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1365.tape R1365.word (explicit_masks _) R1365.groups
      R1365.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1365.weights by decide +kernel]
        exact R1365.endpoints_ok) (sorted_of_strict _ R1365.strict)

theorem row1366 : RowHistogram (V2K14MovingAffine10.part10[6]) := by
  let r := V2K14MovingAffine10.part10[6]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1366.groups R1366.strict
  · rw [show r.sourceIndex = 1397 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1366.tape R1366.word (explicit_masks _) R1366.groups
      R1366.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1366.weights by decide +kernel]
        exact R1366.endpoints_ok) (sorted_of_strict _ R1366.strict)

theorem row1367 : RowHistogram (V2K14MovingAffine10.part10[7]) := by
  let r := V2K14MovingAffine10.part10[7]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1367.groups R1367.strict
  · rw [show r.sourceIndex = 1398 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1367.tape R1367.word (explicit_masks _) R1367.groups
      R1367.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1367.weights by decide +kernel]
        exact R1367.endpoints_ok) (sorted_of_strict _ R1367.strict)

theorem V2K14GroupRows170_covered : ∀ r ∈ V2K14MovingAffine10.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1360
  · exact row1361
  · exact row1362
  · exact row1363
  · exact row1364
  · exact row1365
  · exact row1366
  · exact row1367

end DistinctCycleLengths.V2K14Moving.GroupChecks
