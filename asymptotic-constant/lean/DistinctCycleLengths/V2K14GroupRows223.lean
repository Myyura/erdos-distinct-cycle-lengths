module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1784
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence1785
public import DistinctCycleLengths.V2K14GroupEvidence1786
public import DistinctCycleLengths.V2K14GroupEvidence1787
public import DistinctCycleLengths.V2K14GroupEvidence1788
public import DistinctCycleLengths.V2K14GroupEvidence1789
public import DistinctCycleLengths.V2K14GroupEvidence1790
public import DistinctCycleLengths.V2K14GroupEvidence1791
public import DistinctCycleLengths.V2K14MidShape024

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1784 : RowHistogram (V2K14MovingAffine13.part15[0]) := by
  let r := V2K14MovingAffine13.part15[0]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1784.groups R1784.strict
  · rw [show r.sourceIndex = 1828 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1784.tape R1784.word (explicit_masks _) R1784.groups
      R1784.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1784.weights by decide +kernel]
        exact R1784.endpoints_ok) (sorted_of_strict _ R1784.strict)

theorem row1785 : RowHistogram (V2K14MovingAffine13.part15[1]) := by
  let r := V2K14MovingAffine13.part15[1]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1785.groups R1785.strict
  · rw [show r.sourceIndex = 1829 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1785.tape R1785.word (explicit_masks _) R1785.groups
      R1785.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1785.weights by decide +kernel]
        exact R1785.endpoints_ok) (sorted_of_strict _ R1785.strict)

theorem row1786 : RowHistogram (V2K14MovingAffine13.part15[2]) := by
  let r := V2K14MovingAffine13.part15[2]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1786.groups R1786.strict
  · rw [show r.sourceIndex = 1830 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1786.tape R1786.word (explicit_masks _) R1786.groups
      R1786.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1786.weights by decide +kernel]
        exact R1786.endpoints_ok) (sorted_of_strict _ R1786.strict)

theorem row1787 : RowHistogram (V2K14MovingAffine13.part15[3]) := by
  let r := V2K14MovingAffine13.part15[3]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1787.groups R1787.strict
  · rw [show r.sourceIndex = 1831 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1787.tape R1787.word (explicit_masks _) R1787.groups
      R1787.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1787.weights by decide +kernel]
        exact R1787.endpoints_ok) (sorted_of_strict _ R1787.strict)

theorem row1788 : RowHistogram (V2K14MovingAffine13.part15[4]) := by
  let r := V2K14MovingAffine13.part15[4]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1788.groups R1788.strict
  · rw [show r.sourceIndex = 1832 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1788.tape R1788.word (explicit_masks _) R1788.groups
      R1788.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1788.weights by decide +kernel]
        exact R1788.endpoints_ok) (sorted_of_strict _ R1788.strict)

theorem row1789 : RowHistogram (V2K14MovingAffine13.part15[5]) := by
  let r := V2K14MovingAffine13.part15[5]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1789.groups R1789.strict
  · rw [show r.sourceIndex = 1833 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1789.tape R1789.word (explicit_masks _) R1789.groups
      R1789.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1789.weights by decide +kernel]
        exact R1789.endpoints_ok) (sorted_of_strict _ R1789.strict)

theorem row1790 : RowHistogram (V2K14MovingAffine13.part15[6]) := by
  let r := V2K14MovingAffine13.part15[6]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1790.groups R1790.strict
  · rw [show r.sourceIndex = 1834 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1790.tape R1790.word (explicit_masks _) R1790.groups
      R1790.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1790.weights by decide +kernel]
        exact R1790.endpoints_ok) (sorted_of_strict _ R1790.strict)

theorem row1791 : RowHistogram (V2K14MovingAffine13.part15[7]) := by
  let r := V2K14MovingAffine13.part15[7]
  let s := MidSpectra.shape24
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1791.groups R1791.strict
  · rw [show r.sourceIndex = 1835 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 95 R1791.tape R1791.word (explicit_masks _) R1791.groups
      R1791.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1791.weights by decide +kernel]
        exact R1791.endpoints_ok) (sorted_of_strict _ R1791.strict)

theorem V2K14GroupRows223_covered : ∀ r ∈ V2K14MovingAffine13.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1784
  · exact row1785
  · exact row1786
  · exact row1787
  · exact row1788
  · exact row1789
  · exact row1790
  · exact row1791

end DistinctCycleLengths.V2K14Moving.GroupChecks
