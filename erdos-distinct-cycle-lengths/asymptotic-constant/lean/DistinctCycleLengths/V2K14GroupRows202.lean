module
public import DistinctCycleLengths.V2K14MovingAffine12
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1616
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1617
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1618
public import DistinctCycleLengths.V2K14GroupEvidence1619
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence1620
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1621
public import DistinctCycleLengths.V2K14GroupEvidence1622
public import DistinctCycleLengths.V2K14Shape16
public import DistinctCycleLengths.V2K14GroupEvidence1623

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1616 : RowHistogram (V2K14MovingAffine12.part10[0]) := by
  let r := V2K14MovingAffine12.part10[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1616.groups R1616.strict
  · rw [show r.sourceIndex = 1660 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1616.tape R1616.word (explicit_masks _) R1616.groups
      R1616.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1616.weights by decide +kernel]
        exact R1616.endpoints_ok) (sorted_of_strict _ R1616.strict)

theorem row1617 : RowHistogram (V2K14MovingAffine12.part10[1]) := by
  let r := V2K14MovingAffine12.part10[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1617.groups R1617.strict
  · rw [show r.sourceIndex = 1661 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1617.tape R1617.word (explicit_masks _) R1617.groups
      R1617.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1617.weights by decide +kernel]
        exact R1617.endpoints_ok) (sorted_of_strict _ R1617.strict)

theorem row1618 : RowHistogram (V2K14MovingAffine12.part10[2]) := by
  let r := V2K14MovingAffine12.part10[2]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1618.groups R1618.strict
  · rw [show r.sourceIndex = 1662 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1618.tape R1618.word (explicit_masks _) R1618.groups
      R1618.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1618.weights by decide +kernel]
        exact R1618.endpoints_ok) (sorted_of_strict _ R1618.strict)

theorem row1619 : RowHistogram (V2K14MovingAffine12.part10[3]) := by
  let r := V2K14MovingAffine12.part10[3]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1619.groups R1619.strict
  · rw [show r.sourceIndex = 1663 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R1619.tape R1619.word (explicit_masks _) R1619.groups
      R1619.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1619.weights by decide +kernel]
        exact R1619.endpoints_ok) (sorted_of_strict _ R1619.strict)

theorem row1620 : RowHistogram (V2K14MovingAffine12.part10[4]) := by
  let r := V2K14MovingAffine12.part10[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1620.groups R1620.strict
  · rw [show r.sourceIndex = 1664 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1620.tape R1620.word (explicit_masks _) R1620.groups
      R1620.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1620.weights by decide +kernel]
        exact R1620.endpoints_ok) (sorted_of_strict _ R1620.strict)

theorem row1621 : RowHistogram (V2K14MovingAffine12.part10[5]) := by
  let r := V2K14MovingAffine12.part10[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1621.groups R1621.strict
  · rw [show r.sourceIndex = 1665 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1621.tape R1621.word (explicit_masks _) R1621.groups
      R1621.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1621.weights by decide +kernel]
        exact R1621.endpoints_ok) (sorted_of_strict _ R1621.strict)

theorem row1622 : RowHistogram (V2K14MovingAffine12.part10[6]) := by
  let r := V2K14MovingAffine12.part10[6]
  let s := Spectra.shape66
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1622.groups R1622.strict
  · rw [show r.sourceIndex = 1666 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1622.tape R1622.word (explicit_masks _) R1622.groups
      R1622.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1622.weights by decide +kernel]
        exact R1622.endpoints_ok) (sorted_of_strict _ R1622.strict)

theorem row1623 : RowHistogram (V2K14MovingAffine12.part10[7]) := by
  let r := V2K14MovingAffine12.part10[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1623.groups R1623.strict
  · rw [show r.sourceIndex = 1667 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1623.tape R1623.word (explicit_masks _) R1623.groups
      R1623.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1623.weights by decide +kernel]
        exact R1623.endpoints_ok) (sorted_of_strict _ R1623.strict)

theorem V2K14GroupRows202_covered : ∀ r ∈ V2K14MovingAffine12.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1616
  · exact row1617
  · exact row1618
  · exact row1619
  · exact row1620
  · exact row1621
  · exact row1622
  · exact row1623

end DistinctCycleLengths.V2K14Moving.GroupChecks
