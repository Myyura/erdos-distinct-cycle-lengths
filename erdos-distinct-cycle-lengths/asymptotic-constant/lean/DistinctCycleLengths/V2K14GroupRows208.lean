module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1664
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence1665
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1666
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1667
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1668
public import DistinctCycleLengths.V2K14GroupEvidence1669
public import DistinctCycleLengths.V2K14GroupEvidence1670
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1671
public import DistinctCycleLengths.V2K14MidShape041

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1664 : RowHistogram (V2K14MovingAffine13.part0[0]) := by
  let r := V2K14MovingAffine13.part0[0]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1664.groups R1664.strict
  · rw [show r.sourceIndex = 1708 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1664.tape R1664.word (explicit_masks _) R1664.groups
      R1664.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1664.weights by decide +kernel]
        exact R1664.endpoints_ok) (sorted_of_strict _ R1664.strict)

theorem row1665 : RowHistogram (V2K14MovingAffine13.part0[1]) := by
  let r := V2K14MovingAffine13.part0[1]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1665.groups R1665.strict
  · rw [show r.sourceIndex = 1709 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1665.tape R1665.word (explicit_masks _) R1665.groups
      R1665.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1665.weights by decide +kernel]
        exact R1665.endpoints_ok) (sorted_of_strict _ R1665.strict)

theorem row1666 : RowHistogram (V2K14MovingAffine13.part0[2]) := by
  let r := V2K14MovingAffine13.part0[2]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1666.groups R1666.strict
  · rw [show r.sourceIndex = 1710 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1666.tape R1666.word (explicit_masks _) R1666.groups
      R1666.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1666.weights by decide +kernel]
        exact R1666.endpoints_ok) (sorted_of_strict _ R1666.strict)

theorem row1667 : RowHistogram (V2K14MovingAffine13.part0[3]) := by
  let r := V2K14MovingAffine13.part0[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1667.groups R1667.strict
  · rw [show r.sourceIndex = 1711 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1667.tape R1667.word (explicit_masks _) R1667.groups
      R1667.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1667.weights by decide +kernel]
        exact R1667.endpoints_ok) (sorted_of_strict _ R1667.strict)

theorem row1668 : RowHistogram (V2K14MovingAffine13.part0[4]) := by
  let r := V2K14MovingAffine13.part0[4]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1668.groups R1668.strict
  · rw [show r.sourceIndex = 1712 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1668.tape R1668.word (explicit_masks _) R1668.groups
      R1668.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1668.weights by decide +kernel]
        exact R1668.endpoints_ok) (sorted_of_strict _ R1668.strict)

theorem row1669 : RowHistogram (V2K14MovingAffine13.part0[5]) := by
  let r := V2K14MovingAffine13.part0[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1669.groups R1669.strict
  · rw [show r.sourceIndex = 1713 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1669.tape R1669.word (explicit_masks _) R1669.groups
      R1669.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1669.weights by decide +kernel]
        exact R1669.endpoints_ok) (sorted_of_strict _ R1669.strict)

theorem row1670 : RowHistogram (V2K14MovingAffine13.part0[6]) := by
  let r := V2K14MovingAffine13.part0[6]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1670.groups R1670.strict
  · rw [show r.sourceIndex = 1714 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1670.tape R1670.word (explicit_masks _) R1670.groups
      R1670.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1670.weights by decide +kernel]
        exact R1670.endpoints_ok) (sorted_of_strict _ R1670.strict)

theorem row1671 : RowHistogram (V2K14MovingAffine13.part0[7]) := by
  let r := V2K14MovingAffine13.part0[7]
  let s := MidSpectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1671.groups R1671.strict
  · rw [show r.sourceIndex = 1715 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R1671.tape R1671.word (explicit_masks _) R1671.groups
      R1671.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1671.weights by decide +kernel]
        exact R1671.endpoints_ok) (sorted_of_strict _ R1671.strict)

theorem V2K14GroupRows208_covered : ∀ r ∈ V2K14MovingAffine13.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1664
  · exact row1665
  · exact row1666
  · exact row1667
  · exact row1668
  · exact row1669
  · exact row1670
  · exact row1671

end DistinctCycleLengths.V2K14Moving.GroupChecks
