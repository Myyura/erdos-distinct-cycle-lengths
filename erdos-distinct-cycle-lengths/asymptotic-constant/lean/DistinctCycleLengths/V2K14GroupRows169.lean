module
public import DistinctCycleLengths.V2K14MovingAffine10
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1352
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1353
public import DistinctCycleLengths.V2K14GroupEvidence1354
public import DistinctCycleLengths.V2K14Shape37
public import DistinctCycleLengths.V2K14GroupEvidence1355
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1356
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1357
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1358
public import DistinctCycleLengths.V2K14GroupEvidence1359
public import DistinctCycleLengths.V2K14Shape13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1352 : RowHistogram (V2K14MovingAffine10.part9[0]) := by
  let r := V2K14MovingAffine10.part9[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1352.groups R1352.strict
  · rw [show r.sourceIndex = 1383 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1352.tape R1352.word (explicit_masks _) R1352.groups
      R1352.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1352.weights by decide +kernel]
        exact R1352.endpoints_ok) (sorted_of_strict _ R1352.strict)

theorem row1353 : RowHistogram (V2K14MovingAffine10.part9[1]) := by
  let r := V2K14MovingAffine10.part9[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1353.groups R1353.strict
  · rw [show r.sourceIndex = 1384 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1353.tape R1353.word (explicit_masks _) R1353.groups
      R1353.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1353.weights by decide +kernel]
        exact R1353.endpoints_ok) (sorted_of_strict _ R1353.strict)

theorem row1354 : RowHistogram (V2K14MovingAffine10.part9[2]) := by
  let r := V2K14MovingAffine10.part9[2]
  let s := Spectra.shape151
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1354.groups R1354.strict
  · rw [show r.sourceIndex = 1385 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1354.tape R1354.word (explicit_masks _) R1354.groups
      R1354.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1354.weights by decide +kernel]
        exact R1354.endpoints_ok) (sorted_of_strict _ R1354.strict)

theorem row1355 : RowHistogram (V2K14MovingAffine10.part9[3]) := by
  let r := V2K14MovingAffine10.part9[3]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1355.groups R1355.strict
  · rw [show r.sourceIndex = 1386 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1355.tape R1355.word (explicit_masks _) R1355.groups
      R1355.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1355.weights by decide +kernel]
        exact R1355.endpoints_ok) (sorted_of_strict _ R1355.strict)

theorem row1356 : RowHistogram (V2K14MovingAffine10.part9[4]) := by
  let r := V2K14MovingAffine10.part9[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1356.groups R1356.strict
  · rw [show r.sourceIndex = 1387 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1356.tape R1356.word (explicit_masks _) R1356.groups
      R1356.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1356.weights by decide +kernel]
        exact R1356.endpoints_ok) (sorted_of_strict _ R1356.strict)

theorem row1357 : RowHistogram (V2K14MovingAffine10.part9[5]) := by
  let r := V2K14MovingAffine10.part9[5]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1357.groups R1357.strict
  · rw [show r.sourceIndex = 1388 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1357.tape R1357.word (explicit_masks _) R1357.groups
      R1357.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1357.weights by decide +kernel]
        exact R1357.endpoints_ok) (sorted_of_strict _ R1357.strict)

theorem row1358 : RowHistogram (V2K14MovingAffine10.part9[6]) := by
  let r := V2K14MovingAffine10.part9[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1358.groups R1358.strict
  · rw [show r.sourceIndex = 1389 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1358.tape R1358.word (explicit_masks _) R1358.groups
      R1358.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1358.weights by decide +kernel]
        exact R1358.endpoints_ok) (sorted_of_strict _ R1358.strict)

theorem row1359 : RowHistogram (V2K14MovingAffine10.part9[7]) := by
  let r := V2K14MovingAffine10.part9[7]
  let s := Spectra.shape55
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1359.groups R1359.strict
  · rw [show r.sourceIndex = 1390 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1359.tape R1359.word (explicit_masks _) R1359.groups
      R1359.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1359.weights by decide +kernel]
        exact R1359.endpoints_ok) (sorted_of_strict _ R1359.strict)

theorem V2K14GroupRows169_covered : ∀ r ∈ V2K14MovingAffine10.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1352
  · exact row1353
  · exact row1354
  · exact row1355
  · exact row1356
  · exact row1357
  · exact row1358
  · exact row1359

end DistinctCycleLengths.V2K14Moving.GroupChecks
