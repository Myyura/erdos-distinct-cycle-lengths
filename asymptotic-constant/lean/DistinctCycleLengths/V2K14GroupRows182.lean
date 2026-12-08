module
public import DistinctCycleLengths.V2K14MovingAffine11
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1456
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1457
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1458
public import DistinctCycleLengths.V2K14GroupEvidence1459
public import DistinctCycleLengths.V2K14GroupEvidence1460
public import DistinctCycleLengths.V2K14GroupEvidence1461
public import DistinctCycleLengths.V2K14Shape10
public import DistinctCycleLengths.V2K14GroupEvidence1462
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence1463

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1456 : RowHistogram (V2K14MovingAffine11.part6[0]) := by
  let r := V2K14MovingAffine11.part6[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1456.groups R1456.strict
  · rw [show r.sourceIndex = 1488 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1456.tape R1456.word (explicit_masks _) R1456.groups
      R1456.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1456.weights by decide +kernel]
        exact R1456.endpoints_ok) (sorted_of_strict _ R1456.strict)

theorem row1457 : RowHistogram (V2K14MovingAffine11.part6[1]) := by
  let r := V2K14MovingAffine11.part6[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1457.groups R1457.strict
  · rw [show r.sourceIndex = 1489 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1457.tape R1457.word (explicit_masks _) R1457.groups
      R1457.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1457.weights by decide +kernel]
        exact R1457.endpoints_ok) (sorted_of_strict _ R1457.strict)

theorem row1458 : RowHistogram (V2K14MovingAffine11.part6[2]) := by
  let r := V2K14MovingAffine11.part6[2]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1458.groups R1458.strict
  · rw [show r.sourceIndex = 1490 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1458.tape R1458.word (explicit_masks _) R1458.groups
      R1458.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1458.weights by decide +kernel]
        exact R1458.endpoints_ok) (sorted_of_strict _ R1458.strict)

theorem row1459 : RowHistogram (V2K14MovingAffine11.part6[3]) := by
  let r := V2K14MovingAffine11.part6[3]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1459.groups R1459.strict
  · rw [show r.sourceIndex = 1491 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1459.tape R1459.word (explicit_masks _) R1459.groups
      R1459.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1459.weights by decide +kernel]
        exact R1459.endpoints_ok) (sorted_of_strict _ R1459.strict)

theorem row1460 : RowHistogram (V2K14MovingAffine11.part6[4]) := by
  let r := V2K14MovingAffine11.part6[4]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1460.groups R1460.strict
  · rw [show r.sourceIndex = 1492 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1460.tape R1460.word (explicit_masks _) R1460.groups
      R1460.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1460.weights by decide +kernel]
        exact R1460.endpoints_ok) (sorted_of_strict _ R1460.strict)

theorem row1461 : RowHistogram (V2K14MovingAffine11.part6[5]) := by
  let r := V2K14MovingAffine11.part6[5]
  let s := Spectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1461.groups R1461.strict
  · rw [show r.sourceIndex = 1493 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1461.tape R1461.word (explicit_masks _) R1461.groups
      R1461.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1461.weights by decide +kernel]
        exact R1461.endpoints_ok) (sorted_of_strict _ R1461.strict)

theorem row1462 : RowHistogram (V2K14MovingAffine11.part6[6]) := by
  let r := V2K14MovingAffine11.part6[6]
  let s := Spectra.shape4
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1462.groups R1462.strict
  · rw [show r.sourceIndex = 1494 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1462.tape R1462.word (explicit_masks _) R1462.groups
      R1462.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1462.weights by decide +kernel]
        exact R1462.endpoints_ok) (sorted_of_strict _ R1462.strict)

theorem row1463 : RowHistogram (V2K14MovingAffine11.part6[7]) := by
  let r := V2K14MovingAffine11.part6[7]
  let s := Spectra.shape4
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1463.groups R1463.strict
  · rw [show r.sourceIndex = 1495 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1463.tape R1463.word (explicit_masks _) R1463.groups
      R1463.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1463.weights by decide +kernel]
        exact R1463.endpoints_ok) (sorted_of_strict _ R1463.strict)

theorem V2K14GroupRows182_covered : ∀ r ∈ V2K14MovingAffine11.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1456
  · exact row1457
  · exact row1458
  · exact row1459
  · exact row1460
  · exact row1461
  · exact row1462
  · exact row1463

end DistinctCycleLengths.V2K14Moving.GroupChecks
