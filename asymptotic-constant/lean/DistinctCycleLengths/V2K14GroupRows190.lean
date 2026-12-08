module
public import DistinctCycleLengths.V2K14MovingAffine11
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1520
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1521
public import DistinctCycleLengths.V2K14Shape30
public import DistinctCycleLengths.V2K14GroupEvidence1522
public import DistinctCycleLengths.V2K14GroupEvidence1523
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1524
public import DistinctCycleLengths.V2K14GroupEvidence1525
public import DistinctCycleLengths.V2K14GroupEvidence1526
public import DistinctCycleLengths.V2K14GroupEvidence1527

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1520 : RowHistogram (V2K14MovingAffine11.part14[0]) := by
  let r := V2K14MovingAffine11.part14[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1520.groups R1520.strict
  · rw [show r.sourceIndex = 1552 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1520.tape R1520.word (explicit_masks _) R1520.groups
      R1520.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1520.weights by decide +kernel]
        exact R1520.endpoints_ok) (sorted_of_strict _ R1520.strict)

theorem row1521 : RowHistogram (V2K14MovingAffine11.part14[1]) := by
  let r := V2K14MovingAffine11.part14[1]
  let s := Spectra.shape120
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1521.groups R1521.strict
  · rw [show r.sourceIndex = 1553 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1521.tape R1521.word (explicit_masks _) R1521.groups
      R1521.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1521.weights by decide +kernel]
        exact R1521.endpoints_ok) (sorted_of_strict _ R1521.strict)

theorem row1522 : RowHistogram (V2K14MovingAffine11.part14[2]) := by
  let r := V2K14MovingAffine11.part14[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1522.groups R1522.strict
  · rw [show r.sourceIndex = 1554 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1522.tape R1522.word (explicit_masks _) R1522.groups
      R1522.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1522.weights by decide +kernel]
        exact R1522.endpoints_ok) (sorted_of_strict _ R1522.strict)

theorem row1523 : RowHistogram (V2K14MovingAffine11.part14[3]) := by
  let r := V2K14MovingAffine11.part14[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1523.groups R1523.strict
  · rw [show r.sourceIndex = 1555 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1523.tape R1523.word (explicit_masks _) R1523.groups
      R1523.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1523.weights by decide +kernel]
        exact R1523.endpoints_ok) (sorted_of_strict _ R1523.strict)

theorem row1524 : RowHistogram (V2K14MovingAffine11.part14[4]) := by
  let r := V2K14MovingAffine11.part14[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1524.groups R1524.strict
  · rw [show r.sourceIndex = 1556 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1524.tape R1524.word (explicit_masks _) R1524.groups
      R1524.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1524.weights by decide +kernel]
        exact R1524.endpoints_ok) (sorted_of_strict _ R1524.strict)

theorem row1525 : RowHistogram (V2K14MovingAffine11.part14[5]) := by
  let r := V2K14MovingAffine11.part14[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1525.groups R1525.strict
  · rw [show r.sourceIndex = 1557 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1525.tape R1525.word (explicit_masks _) R1525.groups
      R1525.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1525.weights by decide +kernel]
        exact R1525.endpoints_ok) (sorted_of_strict _ R1525.strict)

theorem row1526 : RowHistogram (V2K14MovingAffine11.part14[6]) := by
  let r := V2K14MovingAffine11.part14[6]
  let s := Spectra.shape70
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1526.groups R1526.strict
  · rw [show r.sourceIndex = 1558 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1526.tape R1526.word (explicit_masks _) R1526.groups
      R1526.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1526.weights by decide +kernel]
        exact R1526.endpoints_ok) (sorted_of_strict _ R1526.strict)

theorem row1527 : RowHistogram (V2K14MovingAffine11.part14[7]) := by
  let r := V2K14MovingAffine11.part14[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1527.groups R1527.strict
  · rw [show r.sourceIndex = 1559 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1527.tape R1527.word (explicit_masks _) R1527.groups
      R1527.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1527.weights by decide +kernel]
        exact R1527.endpoints_ok) (sorted_of_strict _ R1527.strict)

theorem V2K14GroupRows190_covered : ∀ r ∈ V2K14MovingAffine11.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1520
  · exact row1521
  · exact row1522
  · exact row1523
  · exact row1524
  · exact row1525
  · exact row1526
  · exact row1527

end DistinctCycleLengths.V2K14Moving.GroupChecks
