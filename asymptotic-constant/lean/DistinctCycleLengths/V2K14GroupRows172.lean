module
public import DistinctCycleLengths.V2K14MovingAffine10
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1376
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1377
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1378
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence1379
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1380
public import DistinctCycleLengths.V2K14GroupEvidence1381
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1382
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1383

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1376 : RowHistogram (V2K14MovingAffine10.part12[0]) := by
  let r := V2K14MovingAffine10.part12[0]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1376.groups R1376.strict
  · rw [show r.sourceIndex = 1407 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1376.tape R1376.word (explicit_masks _) R1376.groups
      R1376.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1376.weights by decide +kernel]
        exact R1376.endpoints_ok) (sorted_of_strict _ R1376.strict)

theorem row1377 : RowHistogram (V2K14MovingAffine10.part12[1]) := by
  let r := V2K14MovingAffine10.part12[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1377.groups R1377.strict
  · rw [show r.sourceIndex = 1408 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1377.tape R1377.word (explicit_masks _) R1377.groups
      R1377.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1377.weights by decide +kernel]
        exact R1377.endpoints_ok) (sorted_of_strict _ R1377.strict)

theorem row1378 : RowHistogram (V2K14MovingAffine10.part12[2]) := by
  let r := V2K14MovingAffine10.part12[2]
  let s := Spectra.shape126
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1378.groups R1378.strict
  · rw [show r.sourceIndex = 1409 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1378.tape R1378.word (explicit_masks _) R1378.groups
      R1378.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1378.weights by decide +kernel]
        exact R1378.endpoints_ok) (sorted_of_strict _ R1378.strict)

theorem row1379 : RowHistogram (V2K14MovingAffine10.part12[3]) := by
  let r := V2K14MovingAffine10.part12[3]
  let s := Spectra.shape118
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1379.groups R1379.strict
  · rw [show r.sourceIndex = 1410 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1379.tape R1379.word (explicit_masks _) R1379.groups
      R1379.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1379.weights by decide +kernel]
        exact R1379.endpoints_ok) (sorted_of_strict _ R1379.strict)

theorem row1380 : RowHistogram (V2K14MovingAffine10.part12[4]) := by
  let r := V2K14MovingAffine10.part12[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1380.groups R1380.strict
  · rw [show r.sourceIndex = 1411 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1380.tape R1380.word (explicit_masks _) R1380.groups
      R1380.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1380.weights by decide +kernel]
        exact R1380.endpoints_ok) (sorted_of_strict _ R1380.strict)

theorem row1381 : RowHistogram (V2K14MovingAffine10.part12[5]) := by
  let r := V2K14MovingAffine10.part12[5]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1381.groups R1381.strict
  · rw [show r.sourceIndex = 1412 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1381.tape R1381.word (explicit_masks _) R1381.groups
      R1381.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1381.weights by decide +kernel]
        exact R1381.endpoints_ok) (sorted_of_strict _ R1381.strict)

theorem row1382 : RowHistogram (V2K14MovingAffine10.part12[6]) := by
  let r := V2K14MovingAffine10.part12[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1382.groups R1382.strict
  · rw [show r.sourceIndex = 1413 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1382.tape R1382.word (explicit_masks _) R1382.groups
      R1382.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1382.weights by decide +kernel]
        exact R1382.endpoints_ok) (sorted_of_strict _ R1382.strict)

theorem row1383 : RowHistogram (V2K14MovingAffine10.part12[7]) := by
  let r := V2K14MovingAffine10.part12[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1383.groups R1383.strict
  · rw [show r.sourceIndex = 1414 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1383.tape R1383.word (explicit_masks _) R1383.groups
      R1383.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1383.weights by decide +kernel]
        exact R1383.endpoints_ok) (sorted_of_strict _ R1383.strict)

theorem V2K14GroupRows172_covered : ∀ r ∈ V2K14MovingAffine10.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1376
  · exact row1377
  · exact row1378
  · exact row1379
  · exact row1380
  · exact row1381
  · exact row1382
  · exact row1383

end DistinctCycleLengths.V2K14Moving.GroupChecks
