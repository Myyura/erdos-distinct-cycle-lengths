module
public import DistinctCycleLengths.V2K14MovingAffine11
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1424
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1425
public import DistinctCycleLengths.V2K14Shape05
public import DistinctCycleLengths.V2K14GroupEvidence1426
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence1427
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence1428
public import DistinctCycleLengths.V2K14Shape19
public import DistinctCycleLengths.V2K14GroupEvidence1429
public import DistinctCycleLengths.V2K14Shape30
public import DistinctCycleLengths.V2K14GroupEvidence1430
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1431
public import DistinctCycleLengths.V2K14Shape01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1424 : RowHistogram (V2K14MovingAffine11.part2[0]) := by
  let r := V2K14MovingAffine11.part2[0]
  let s := Spectra.shape19
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1424.groups R1424.strict
  · rw [show r.sourceIndex = 1456 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1424.tape R1424.word (explicit_masks _) R1424.groups
      R1424.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1424.weights by decide +kernel]
        exact R1424.endpoints_ok) (sorted_of_strict _ R1424.strict)

theorem row1425 : RowHistogram (V2K14MovingAffine11.part2[1]) := by
  let r := V2K14MovingAffine11.part2[1]
  let s := Spectra.shape22
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1425.groups R1425.strict
  · rw [show r.sourceIndex = 1457 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1425.tape R1425.word (explicit_masks _) R1425.groups
      R1425.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1425.weights by decide +kernel]
        exact R1425.endpoints_ok) (sorted_of_strict _ R1425.strict)

theorem row1426 : RowHistogram (V2K14MovingAffine11.part2[2]) := by
  let r := V2K14MovingAffine11.part2[2]
  let s := Spectra.shape107
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1426.groups R1426.strict
  · rw [show r.sourceIndex = 1458 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1426.tape R1426.word (explicit_masks _) R1426.groups
      R1426.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1426.weights by decide +kernel]
        exact R1426.endpoints_ok) (sorted_of_strict _ R1426.strict)

theorem row1427 : RowHistogram (V2K14MovingAffine11.part2[3]) := by
  let r := V2K14MovingAffine11.part2[3]
  let s := Spectra.shape134
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1427.groups R1427.strict
  · rw [show r.sourceIndex = 1459 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1427.tape R1427.word (explicit_masks _) R1427.groups
      R1427.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1427.weights by decide +kernel]
        exact R1427.endpoints_ok) (sorted_of_strict _ R1427.strict)

theorem row1428 : RowHistogram (V2K14MovingAffine11.part2[4]) := by
  let r := V2K14MovingAffine11.part2[4]
  let s := Spectra.shape76
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1428.groups R1428.strict
  · rw [show r.sourceIndex = 1460 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1428.tape R1428.word (explicit_masks _) R1428.groups
      R1428.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1428.weights by decide +kernel]
        exact R1428.endpoints_ok) (sorted_of_strict _ R1428.strict)

theorem row1429 : RowHistogram (V2K14MovingAffine11.part2[5]) := by
  let r := V2K14MovingAffine11.part2[5]
  let s := Spectra.shape121
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1429.groups R1429.strict
  · rw [show r.sourceIndex = 1461 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1429.tape R1429.word (explicit_masks _) R1429.groups
      R1429.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1429.weights by decide +kernel]
        exact R1429.endpoints_ok) (sorted_of_strict _ R1429.strict)

theorem row1430 : RowHistogram (V2K14MovingAffine11.part2[6]) := by
  let r := V2K14MovingAffine11.part2[6]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1430.groups R1430.strict
  · rw [show r.sourceIndex = 1462 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1430.tape R1430.word (explicit_masks _) R1430.groups
      R1430.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1430.weights by decide +kernel]
        exact R1430.endpoints_ok) (sorted_of_strict _ R1430.strict)

theorem row1431 : RowHistogram (V2K14MovingAffine11.part2[7]) := by
  let r := V2K14MovingAffine11.part2[7]
  let s := Spectra.shape4
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1431.groups R1431.strict
  · rw [show r.sourceIndex = 1463 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1431.tape R1431.word (explicit_masks _) R1431.groups
      R1431.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1431.weights by decide +kernel]
        exact R1431.endpoints_ok) (sorted_of_strict _ R1431.strict)

theorem V2K14GroupRows178_covered : ∀ r ∈ V2K14MovingAffine11.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1424
  · exact row1425
  · exact row1426
  · exact row1427
  · exact row1428
  · exact row1429
  · exact row1430
  · exact row1431

end DistinctCycleLengths.V2K14Moving.GroupChecks
