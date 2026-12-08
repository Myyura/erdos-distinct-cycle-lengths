module
public import DistinctCycleLengths.V2K14MovingAffine12
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1552
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1553
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1554
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1555
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence1556
public import DistinctCycleLengths.V2K14GroupEvidence1557
public import DistinctCycleLengths.V2K14GroupEvidence1558
public import DistinctCycleLengths.V2K14GroupEvidence1559
public import DistinctCycleLengths.V2K14Shape04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1552 : RowHistogram (V2K14MovingAffine12.part2[0]) := by
  let r := V2K14MovingAffine12.part2[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1552.groups R1552.strict
  · rw [show r.sourceIndex = 1596 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1552.tape R1552.word (explicit_masks _) R1552.groups
      R1552.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1552.weights by decide +kernel]
        exact R1552.endpoints_ok) (sorted_of_strict _ R1552.strict)

theorem row1553 : RowHistogram (V2K14MovingAffine12.part2[1]) := by
  let r := V2K14MovingAffine12.part2[1]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1553.groups R1553.strict
  · rw [show r.sourceIndex = 1597 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1553.tape R1553.word (explicit_masks _) R1553.groups
      R1553.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1553.weights by decide +kernel]
        exact R1553.endpoints_ok) (sorted_of_strict _ R1553.strict)

theorem row1554 : RowHistogram (V2K14MovingAffine12.part2[2]) := by
  let r := V2K14MovingAffine12.part2[2]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1554.groups R1554.strict
  · rw [show r.sourceIndex = 1598 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1554.tape R1554.word (explicit_masks _) R1554.groups
      R1554.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1554.weights by decide +kernel]
        exact R1554.endpoints_ok) (sorted_of_strict _ R1554.strict)

theorem row1555 : RowHistogram (V2K14MovingAffine12.part2[3]) := by
  let r := V2K14MovingAffine12.part2[3]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1555.groups R1555.strict
  · rw [show r.sourceIndex = 1599 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1555.tape R1555.word (explicit_masks _) R1555.groups
      R1555.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1555.weights by decide +kernel]
        exact R1555.endpoints_ok) (sorted_of_strict _ R1555.strict)

theorem row1556 : RowHistogram (V2K14MovingAffine12.part2[4]) := by
  let r := V2K14MovingAffine12.part2[4]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1556.groups R1556.strict
  · rw [show r.sourceIndex = 1600 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1556.tape R1556.word (explicit_masks _) R1556.groups
      R1556.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1556.weights by decide +kernel]
        exact R1556.endpoints_ok) (sorted_of_strict _ R1556.strict)

theorem row1557 : RowHistogram (V2K14MovingAffine12.part2[5]) := by
  let r := V2K14MovingAffine12.part2[5]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1557.groups R1557.strict
  · rw [show r.sourceIndex = 1601 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1557.tape R1557.word (explicit_masks _) R1557.groups
      R1557.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1557.weights by decide +kernel]
        exact R1557.endpoints_ok) (sorted_of_strict _ R1557.strict)

theorem row1558 : RowHistogram (V2K14MovingAffine12.part2[6]) := by
  let r := V2K14MovingAffine12.part2[6]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1558.groups R1558.strict
  · rw [show r.sourceIndex = 1602 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1558.tape R1558.word (explicit_masks _) R1558.groups
      R1558.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1558.weights by decide +kernel]
        exact R1558.endpoints_ok) (sorted_of_strict _ R1558.strict)

theorem row1559 : RowHistogram (V2K14MovingAffine12.part2[7]) := by
  let r := V2K14MovingAffine12.part2[7]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1559.groups R1559.strict
  · rw [show r.sourceIndex = 1603 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1559.tape R1559.word (explicit_masks _) R1559.groups
      R1559.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1559.weights by decide +kernel]
        exact R1559.endpoints_ok) (sorted_of_strict _ R1559.strict)

theorem V2K14GroupRows194_covered : ∀ r ∈ V2K14MovingAffine12.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1552
  · exact row1553
  · exact row1554
  · exact row1555
  · exact row1556
  · exact row1557
  · exact row1558
  · exact row1559

end DistinctCycleLengths.V2K14Moving.GroupChecks
