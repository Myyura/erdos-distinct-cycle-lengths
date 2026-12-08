module
public import DistinctCycleLengths.V2K14MovingAffine10
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1384
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence1385
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1386
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence1387
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence1388
public import DistinctCycleLengths.V2K14Shape37
public import DistinctCycleLengths.V2K14GroupEvidence1389
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1390
public import DistinctCycleLengths.V2K14GroupEvidence1391
public import DistinctCycleLengths.V2K14Shape17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1384 : RowHistogram (V2K14MovingAffine10.part13[0]) := by
  let r := V2K14MovingAffine10.part13[0]
  let s := Spectra.shape99
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1384.groups R1384.strict
  · rw [show r.sourceIndex = 1415 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1384.tape R1384.word (explicit_masks _) R1384.groups
      R1384.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1384.weights by decide +kernel]
        exact R1384.endpoints_ok) (sorted_of_strict _ R1384.strict)

theorem row1385 : RowHistogram (V2K14MovingAffine10.part13[1]) := by
  let r := V2K14MovingAffine10.part13[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1385.groups R1385.strict
  · rw [show r.sourceIndex = 1416 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1385.tape R1385.word (explicit_masks _) R1385.groups
      R1385.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1385.weights by decide +kernel]
        exact R1385.endpoints_ok) (sorted_of_strict _ R1385.strict)

theorem row1386 : RowHistogram (V2K14MovingAffine10.part13[2]) := by
  let r := V2K14MovingAffine10.part13[2]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1386.groups R1386.strict
  · rw [show r.sourceIndex = 1417 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1386.tape R1386.word (explicit_masks _) R1386.groups
      R1386.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1386.weights by decide +kernel]
        exact R1386.endpoints_ok) (sorted_of_strict _ R1386.strict)

theorem row1387 : RowHistogram (V2K14MovingAffine10.part13[3]) := by
  let r := V2K14MovingAffine10.part13[3]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1387.groups R1387.strict
  · rw [show r.sourceIndex = 1418 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1387.tape R1387.word (explicit_masks _) R1387.groups
      R1387.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1387.weights by decide +kernel]
        exact R1387.endpoints_ok) (sorted_of_strict _ R1387.strict)

theorem row1388 : RowHistogram (V2K14MovingAffine10.part13[4]) := by
  let r := V2K14MovingAffine10.part13[4]
  let s := Spectra.shape150
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1388.groups R1388.strict
  · rw [show r.sourceIndex = 1419 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1388.tape R1388.word (explicit_masks _) R1388.groups
      R1388.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1388.weights by decide +kernel]
        exact R1388.endpoints_ok) (sorted_of_strict _ R1388.strict)

theorem row1389 : RowHistogram (V2K14MovingAffine10.part13[5]) := by
  let r := V2K14MovingAffine10.part13[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1389.groups R1389.strict
  · rw [show r.sourceIndex = 1420 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1389.tape R1389.word (explicit_masks _) R1389.groups
      R1389.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1389.weights by decide +kernel]
        exact R1389.endpoints_ok) (sorted_of_strict _ R1389.strict)

theorem row1390 : RowHistogram (V2K14MovingAffine10.part13[6]) := by
  let r := V2K14MovingAffine10.part13[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1390.groups R1390.strict
  · rw [show r.sourceIndex = 1421 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1390.tape R1390.word (explicit_masks _) R1390.groups
      R1390.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1390.weights by decide +kernel]
        exact R1390.endpoints_ok) (sorted_of_strict _ R1390.strict)

theorem row1391 : RowHistogram (V2K14MovingAffine10.part13[7]) := by
  let r := V2K14MovingAffine10.part13[7]
  let s := Spectra.shape70
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1391.groups R1391.strict
  · rw [show r.sourceIndex = 1422 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1391.tape R1391.word (explicit_masks _) R1391.groups
      R1391.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1391.weights by decide +kernel]
        exact R1391.endpoints_ok) (sorted_of_strict _ R1391.strict)

theorem V2K14GroupRows173_covered : ∀ r ∈ V2K14MovingAffine10.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1384
  · exact row1385
  · exact row1386
  · exact row1387
  · exact row1388
  · exact row1389
  · exact row1390
  · exact row1391

end DistinctCycleLengths.V2K14Moving.GroupChecks
