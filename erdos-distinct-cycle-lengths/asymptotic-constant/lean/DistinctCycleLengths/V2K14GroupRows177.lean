module
public import DistinctCycleLengths.V2K14MovingAffine11
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1416
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence1417
public import DistinctCycleLengths.V2K14Shape19
public import DistinctCycleLengths.V2K14GroupEvidence1418
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence1419
public import DistinctCycleLengths.V2K14Shape10
public import DistinctCycleLengths.V2K14GroupEvidence1420
public import DistinctCycleLengths.V2K14Shape21
public import DistinctCycleLengths.V2K14GroupEvidence1421
public import DistinctCycleLengths.V2K14Shape13
public import DistinctCycleLengths.V2K14GroupEvidence1422
public import DistinctCycleLengths.V2K14Shape05
public import DistinctCycleLengths.V2K14GroupEvidence1423
public import DistinctCycleLengths.V2K14Shape26

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1416 : RowHistogram (V2K14MovingAffine11.part1[0]) := by
  let r := V2K14MovingAffine11.part1[0]
  let s := Spectra.shape101
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1416.groups R1416.strict
  · rw [show r.sourceIndex = 1448 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1416.tape R1416.word (explicit_masks _) R1416.groups
      R1416.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1416.weights by decide +kernel]
        exact R1416.endpoints_ok) (sorted_of_strict _ R1416.strict)

theorem row1417 : RowHistogram (V2K14MovingAffine11.part1[1]) := by
  let r := V2K14MovingAffine11.part1[1]
  let s := Spectra.shape78
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1417.groups R1417.strict
  · rw [show r.sourceIndex = 1449 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1417.tape R1417.word (explicit_masks _) R1417.groups
      R1417.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1417.weights by decide +kernel]
        exact R1417.endpoints_ok) (sorted_of_strict _ R1417.strict)

theorem row1418 : RowHistogram (V2K14MovingAffine11.part1[2]) := by
  let r := V2K14MovingAffine11.part1[2]
  let s := Spectra.shape99
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1418.groups R1418.strict
  · rw [show r.sourceIndex = 1450 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1418.tape R1418.word (explicit_masks _) R1418.groups
      R1418.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1418.weights by decide +kernel]
        exact R1418.endpoints_ok) (sorted_of_strict _ R1418.strict)

theorem row1419 : RowHistogram (V2K14MovingAffine11.part1[3]) := by
  let r := V2K14MovingAffine11.part1[3]
  let s := Spectra.shape43
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1419.groups R1419.strict
  · rw [show r.sourceIndex = 1451 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1419.tape R1419.word (explicit_masks _) R1419.groups
      R1419.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1419.weights by decide +kernel]
        exact R1419.endpoints_ok) (sorted_of_strict _ R1419.strict)

theorem row1420 : RowHistogram (V2K14MovingAffine11.part1[4]) := by
  let r := V2K14MovingAffine11.part1[4]
  let s := Spectra.shape85
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1420.groups R1420.strict
  · rw [show r.sourceIndex = 1452 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1420.tape R1420.word (explicit_masks _) R1420.groups
      R1420.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1420.weights by decide +kernel]
        exact R1420.endpoints_ok) (sorted_of_strict _ R1420.strict)

theorem row1421 : RowHistogram (V2K14MovingAffine11.part1[5]) := by
  let r := V2K14MovingAffine11.part1[5]
  let s := Spectra.shape53
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1421.groups R1421.strict
  · rw [show r.sourceIndex = 1453 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1421.tape R1421.word (explicit_masks _) R1421.groups
      R1421.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1421.weights by decide +kernel]
        exact R1421.endpoints_ok) (sorted_of_strict _ R1421.strict)

theorem row1422 : RowHistogram (V2K14MovingAffine11.part1[6]) := by
  let r := V2K14MovingAffine11.part1[6]
  let s := Spectra.shape23
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1422.groups R1422.strict
  · rw [show r.sourceIndex = 1454 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1422.tape R1422.word (explicit_masks _) R1422.groups
      R1422.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1422.weights by decide +kernel]
        exact R1422.endpoints_ok) (sorted_of_strict _ R1422.strict)

theorem row1423 : RowHistogram (V2K14MovingAffine11.part1[7]) := by
  let r := V2K14MovingAffine11.part1[7]
  let s := Spectra.shape107
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1423.groups R1423.strict
  · rw [show r.sourceIndex = 1455 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1423.tape R1423.word (explicit_masks _) R1423.groups
      R1423.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1423.weights by decide +kernel]
        exact R1423.endpoints_ok) (sorted_of_strict _ R1423.strict)

theorem V2K14GroupRows177_covered : ∀ r ∈ V2K14MovingAffine11.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1416
  · exact row1417
  · exact row1418
  · exact row1419
  · exact row1420
  · exact row1421
  · exact row1422
  · exact row1423

end DistinctCycleLengths.V2K14Moving.GroupChecks
