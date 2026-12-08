module
public import DistinctCycleLengths.V2K14MovingAffine11
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1488
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1489
public import DistinctCycleLengths.V2K14GroupEvidence1490
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1491
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1492
public import DistinctCycleLengths.V2K14GroupEvidence1493
public import DistinctCycleLengths.V2K14GroupEvidence1494
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1495

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1488 : RowHistogram (V2K14MovingAffine11.part10[0]) := by
  let r := V2K14MovingAffine11.part10[0]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1488.groups R1488.strict
  · rw [show r.sourceIndex = 1520 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1488.tape R1488.word (explicit_masks _) R1488.groups
      R1488.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1488.weights by decide +kernel]
        exact R1488.endpoints_ok) (sorted_of_strict _ R1488.strict)

theorem row1489 : RowHistogram (V2K14MovingAffine11.part10[1]) := by
  let r := V2K14MovingAffine11.part10[1]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1489.groups R1489.strict
  · rw [show r.sourceIndex = 1521 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1489.tape R1489.word (explicit_masks _) R1489.groups
      R1489.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1489.weights by decide +kernel]
        exact R1489.endpoints_ok) (sorted_of_strict _ R1489.strict)

theorem row1490 : RowHistogram (V2K14MovingAffine11.part10[2]) := by
  let r := V2K14MovingAffine11.part10[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1490.groups R1490.strict
  · rw [show r.sourceIndex = 1522 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1490.tape R1490.word (explicit_masks _) R1490.groups
      R1490.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1490.weights by decide +kernel]
        exact R1490.endpoints_ok) (sorted_of_strict _ R1490.strict)

theorem row1491 : RowHistogram (V2K14MovingAffine11.part10[3]) := by
  let r := V2K14MovingAffine11.part10[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1491.groups R1491.strict
  · rw [show r.sourceIndex = 1523 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1491.tape R1491.word (explicit_masks _) R1491.groups
      R1491.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1491.weights by decide +kernel]
        exact R1491.endpoints_ok) (sorted_of_strict _ R1491.strict)

theorem row1492 : RowHistogram (V2K14MovingAffine11.part10[4]) := by
  let r := V2K14MovingAffine11.part10[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1492.groups R1492.strict
  · rw [show r.sourceIndex = 1524 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1492.tape R1492.word (explicit_masks _) R1492.groups
      R1492.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1492.weights by decide +kernel]
        exact R1492.endpoints_ok) (sorted_of_strict _ R1492.strict)

theorem row1493 : RowHistogram (V2K14MovingAffine11.part10[5]) := by
  let r := V2K14MovingAffine11.part10[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1493.groups R1493.strict
  · rw [show r.sourceIndex = 1525 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1493.tape R1493.word (explicit_masks _) R1493.groups
      R1493.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1493.weights by decide +kernel]
        exact R1493.endpoints_ok) (sorted_of_strict _ R1493.strict)

theorem row1494 : RowHistogram (V2K14MovingAffine11.part10[6]) := by
  let r := V2K14MovingAffine11.part10[6]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1494.groups R1494.strict
  · rw [show r.sourceIndex = 1526 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1494.tape R1494.word (explicit_masks _) R1494.groups
      R1494.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1494.weights by decide +kernel]
        exact R1494.endpoints_ok) (sorted_of_strict _ R1494.strict)

theorem row1495 : RowHistogram (V2K14MovingAffine11.part10[7]) := by
  let r := V2K14MovingAffine11.part10[7]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1495.groups R1495.strict
  · rw [show r.sourceIndex = 1527 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1495.tape R1495.word (explicit_masks _) R1495.groups
      R1495.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1495.weights by decide +kernel]
        exact R1495.endpoints_ok) (sorted_of_strict _ R1495.strict)

theorem V2K14GroupRows186_covered : ∀ r ∈ V2K14MovingAffine11.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1488
  · exact row1489
  · exact row1490
  · exact row1491
  · exact row1492
  · exact row1493
  · exact row1494
  · exact row1495

end DistinctCycleLengths.V2K14Moving.GroupChecks
