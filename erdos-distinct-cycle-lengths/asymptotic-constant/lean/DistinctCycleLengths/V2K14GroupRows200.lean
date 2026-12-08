module
public import DistinctCycleLengths.V2K14MovingAffine12
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1600
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1601
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1602
public import DistinctCycleLengths.V2K14Shape22
public import DistinctCycleLengths.V2K14GroupEvidence1603
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1604
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence1605
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1606
public import DistinctCycleLengths.V2K14GroupEvidence1607
public import DistinctCycleLengths.V2K14Shape33

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1600 : RowHistogram (V2K14MovingAffine12.part8[0]) := by
  let r := V2K14MovingAffine12.part8[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1600.groups R1600.strict
  · rw [show r.sourceIndex = 1644 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1600.tape R1600.word (explicit_masks _) R1600.groups
      R1600.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1600.weights by decide +kernel]
        exact R1600.endpoints_ok) (sorted_of_strict _ R1600.strict)

theorem row1601 : RowHistogram (V2K14MovingAffine12.part8[1]) := by
  let r := V2K14MovingAffine12.part8[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1601.groups R1601.strict
  · rw [show r.sourceIndex = 1645 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1601.tape R1601.word (explicit_masks _) R1601.groups
      R1601.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1601.weights by decide +kernel]
        exact R1601.endpoints_ok) (sorted_of_strict _ R1601.strict)

theorem row1602 : RowHistogram (V2K14MovingAffine12.part8[2]) := by
  let r := V2K14MovingAffine12.part8[2]
  let s := Spectra.shape90
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1602.groups R1602.strict
  · rw [show r.sourceIndex = 1646 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1602.tape R1602.word (explicit_masks _) R1602.groups
      R1602.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1602.weights by decide +kernel]
        exact R1602.endpoints_ok) (sorted_of_strict _ R1602.strict)

theorem row1603 : RowHistogram (V2K14MovingAffine12.part8[3]) := by
  let r := V2K14MovingAffine12.part8[3]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1603.groups R1603.strict
  · rw [show r.sourceIndex = 1647 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1603.tape R1603.word (explicit_masks _) R1603.groups
      R1603.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1603.weights by decide +kernel]
        exact R1603.endpoints_ok) (sorted_of_strict _ R1603.strict)

theorem row1604 : RowHistogram (V2K14MovingAffine12.part8[4]) := by
  let r := V2K14MovingAffine12.part8[4]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1604.groups R1604.strict
  · rw [show r.sourceIndex = 1648 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1604.tape R1604.word (explicit_masks _) R1604.groups
      R1604.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1604.weights by decide +kernel]
        exact R1604.endpoints_ok) (sorted_of_strict _ R1604.strict)

theorem row1605 : RowHistogram (V2K14MovingAffine12.part8[5]) := by
  let r := V2K14MovingAffine12.part8[5]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1605.groups R1605.strict
  · rw [show r.sourceIndex = 1649 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1605.tape R1605.word (explicit_masks _) R1605.groups
      R1605.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1605.weights by decide +kernel]
        exact R1605.endpoints_ok) (sorted_of_strict _ R1605.strict)

theorem row1606 : RowHistogram (V2K14MovingAffine12.part8[6]) := by
  let r := V2K14MovingAffine12.part8[6]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1606.groups R1606.strict
  · rw [show r.sourceIndex = 1650 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1606.tape R1606.word (explicit_masks _) R1606.groups
      R1606.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1606.weights by decide +kernel]
        exact R1606.endpoints_ok) (sorted_of_strict _ R1606.strict)

theorem row1607 : RowHistogram (V2K14MovingAffine12.part8[7]) := by
  let r := V2K14MovingAffine12.part8[7]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1607.groups R1607.strict
  · rw [show r.sourceIndex = 1651 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1607.tape R1607.word (explicit_masks _) R1607.groups
      R1607.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1607.weights by decide +kernel]
        exact R1607.endpoints_ok) (sorted_of_strict _ R1607.strict)

theorem V2K14GroupRows200_covered : ∀ r ∈ V2K14MovingAffine12.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1600
  · exact row1601
  · exact row1602
  · exact row1603
  · exact row1604
  · exact row1605
  · exact row1606
  · exact row1607

end DistinctCycleLengths.V2K14Moving.GroupChecks
