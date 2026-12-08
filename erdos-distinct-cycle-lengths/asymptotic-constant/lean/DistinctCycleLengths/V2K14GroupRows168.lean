module
public import DistinctCycleLengths.V2K14MovingAffine10
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1344
public import DistinctCycleLengths.V2K14Shape11
public import DistinctCycleLengths.V2K14GroupEvidence1345
public import DistinctCycleLengths.V2K14Shape15
public import DistinctCycleLengths.V2K14GroupEvidence1346
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1347
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence1348
public import DistinctCycleLengths.V2K14Shape38
public import DistinctCycleLengths.V2K14GroupEvidence1349
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence1350
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1351
public import DistinctCycleLengths.V2K14Shape00

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1344 : RowHistogram (V2K14MovingAffine10.part8[0]) := by
  let r := V2K14MovingAffine10.part8[0]
  let s := Spectra.shape44
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1344.groups R1344.strict
  · rw [show r.sourceIndex = 1375 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1344.tape R1344.word (explicit_masks _) R1344.groups
      R1344.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1344.weights by decide +kernel]
        exact R1344.endpoints_ok) (sorted_of_strict _ R1344.strict)

theorem row1345 : RowHistogram (V2K14MovingAffine10.part8[1]) := by
  let r := V2K14MovingAffine10.part8[1]
  let s := Spectra.shape60
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1345.groups R1345.strict
  · rw [show r.sourceIndex = 1376 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1345.tape R1345.word (explicit_masks _) R1345.groups
      R1345.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1345.weights by decide +kernel]
        exact R1345.endpoints_ok) (sorted_of_strict _ R1345.strict)

theorem row1346 : RowHistogram (V2K14MovingAffine10.part8[2]) := by
  let r := V2K14MovingAffine10.part8[2]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1346.groups R1346.strict
  · rw [show r.sourceIndex = 1377 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1346.tape R1346.word (explicit_masks _) R1346.groups
      R1346.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1346.weights by decide +kernel]
        exact R1346.endpoints_ok) (sorted_of_strict _ R1346.strict)

theorem row1347 : RowHistogram (V2K14MovingAffine10.part8[3]) := by
  let r := V2K14MovingAffine10.part8[3]
  let s := Spectra.shape101
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1347.groups R1347.strict
  · rw [show r.sourceIndex = 1378 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1347.tape R1347.word (explicit_masks _) R1347.groups
      R1347.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1347.weights by decide +kernel]
        exact R1347.endpoints_ok) (sorted_of_strict _ R1347.strict)

theorem row1348 : RowHistogram (V2K14MovingAffine10.part8[4]) := by
  let r := V2K14MovingAffine10.part8[4]
  let s := Spectra.shape154
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1348.groups R1348.strict
  · rw [show r.sourceIndex = 1379 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1348.tape R1348.word (explicit_masks _) R1348.groups
      R1348.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1348.weights by decide +kernel]
        exact R1348.endpoints_ok) (sorted_of_strict _ R1348.strict)

theorem row1349 : RowHistogram (V2K14MovingAffine10.part8[5]) := by
  let r := V2K14MovingAffine10.part8[5]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1349.groups R1349.strict
  · rw [show r.sourceIndex = 1380 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R1349.tape R1349.word (explicit_masks _) R1349.groups
      R1349.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1349.weights by decide +kernel]
        exact R1349.endpoints_ok) (sorted_of_strict _ R1349.strict)

theorem row1350 : RowHistogram (V2K14MovingAffine10.part8[6]) := by
  let r := V2K14MovingAffine10.part8[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1350.groups R1350.strict
  · rw [show r.sourceIndex = 1381 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1350.tape R1350.word (explicit_masks _) R1350.groups
      R1350.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1350.weights by decide +kernel]
        exact R1350.endpoints_ok) (sorted_of_strict _ R1350.strict)

theorem row1351 : RowHistogram (V2K14MovingAffine10.part8[7]) := by
  let r := V2K14MovingAffine10.part8[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1351.groups R1351.strict
  · rw [show r.sourceIndex = 1382 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1351.tape R1351.word (explicit_masks _) R1351.groups
      R1351.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1351.weights by decide +kernel]
        exact R1351.endpoints_ok) (sorted_of_strict _ R1351.strict)

theorem V2K14GroupRows168_covered : ∀ r ∈ V2K14MovingAffine10.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1344
  · exact row1345
  · exact row1346
  · exact row1347
  · exact row1348
  · exact row1349
  · exact row1350
  · exact row1351

end DistinctCycleLengths.V2K14Moving.GroupChecks
