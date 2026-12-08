module
public import DistinctCycleLengths.V2K14MovingAffine12
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1648
public import DistinctCycleLengths.V2K14Shape22
public import DistinctCycleLengths.V2K14GroupEvidence1649
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1650
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1651
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence1652
public import DistinctCycleLengths.V2K14Shape37
public import DistinctCycleLengths.V2K14GroupEvidence1653
public import DistinctCycleLengths.V2K14Shape10
public import DistinctCycleLengths.V2K14GroupEvidence1654
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence1655

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1648 : RowHistogram (V2K14MovingAffine12.part14[0]) := by
  let r := V2K14MovingAffine12.part14[0]
  let s := Spectra.shape89
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1648.groups R1648.strict
  · rw [show r.sourceIndex = 1692 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1648.tape R1648.word (explicit_masks _) R1648.groups
      R1648.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1648.weights by decide +kernel]
        exact R1648.endpoints_ok) (sorted_of_strict _ R1648.strict)

theorem row1649 : RowHistogram (V2K14MovingAffine12.part14[1]) := by
  let r := V2K14MovingAffine12.part14[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1649.groups R1649.strict
  · rw [show r.sourceIndex = 1693 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1649.tape R1649.word (explicit_masks _) R1649.groups
      R1649.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1649.weights by decide +kernel]
        exact R1649.endpoints_ok) (sorted_of_strict _ R1649.strict)

theorem row1650 : RowHistogram (V2K14MovingAffine12.part14[2]) := by
  let r := V2K14MovingAffine12.part14[2]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1650.groups R1650.strict
  · rw [show r.sourceIndex = 1694 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1650.tape R1650.word (explicit_masks _) R1650.groups
      R1650.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1650.weights by decide +kernel]
        exact R1650.endpoints_ok) (sorted_of_strict _ R1650.strict)

theorem row1651 : RowHistogram (V2K14MovingAffine12.part14[3]) := by
  let r := V2K14MovingAffine12.part14[3]
  let s := Spectra.shape4
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1651.groups R1651.strict
  · rw [show r.sourceIndex = 1695 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1651.tape R1651.word (explicit_masks _) R1651.groups
      R1651.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1651.weights by decide +kernel]
        exact R1651.endpoints_ok) (sorted_of_strict _ R1651.strict)

theorem row1652 : RowHistogram (V2K14MovingAffine12.part14[4]) := by
  let r := V2K14MovingAffine12.part14[4]
  let s := Spectra.shape150
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1652.groups R1652.strict
  · rw [show r.sourceIndex = 1696 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1652.tape R1652.word (explicit_masks _) R1652.groups
      R1652.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1652.weights by decide +kernel]
        exact R1652.endpoints_ok) (sorted_of_strict _ R1652.strict)

theorem row1653 : RowHistogram (V2K14MovingAffine12.part14[5]) := by
  let r := V2K14MovingAffine12.part14[5]
  let s := Spectra.shape42
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1653.groups R1653.strict
  · rw [show r.sourceIndex = 1697 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1653.tape R1653.word (explicit_masks _) R1653.groups
      R1653.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1653.weights by decide +kernel]
        exact R1653.endpoints_ok) (sorted_of_strict _ R1653.strict)

theorem row1654 : RowHistogram (V2K14MovingAffine12.part14[6]) := by
  let r := V2K14MovingAffine12.part14[6]
  let s := Spectra.shape107
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1654.groups R1654.strict
  · rw [show r.sourceIndex = 1698 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1654.tape R1654.word (explicit_masks _) R1654.groups
      R1654.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1654.weights by decide +kernel]
        exact R1654.endpoints_ok) (sorted_of_strict _ R1654.strict)

theorem row1655 : RowHistogram (V2K14MovingAffine12.part14[7]) := by
  let r := V2K14MovingAffine12.part14[7]
  let s := Spectra.shape107
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1655.groups R1655.strict
  · rw [show r.sourceIndex = 1699 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1655.tape R1655.word (explicit_masks _) R1655.groups
      R1655.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1655.weights by decide +kernel]
        exact R1655.endpoints_ok) (sorted_of_strict _ R1655.strict)

theorem V2K14GroupRows206_covered : ∀ r ∈ V2K14MovingAffine12.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1648
  · exact row1649
  · exact row1650
  · exact row1651
  · exact row1652
  · exact row1653
  · exact row1654
  · exact row1655

end DistinctCycleLengths.V2K14Moving.GroupChecks
