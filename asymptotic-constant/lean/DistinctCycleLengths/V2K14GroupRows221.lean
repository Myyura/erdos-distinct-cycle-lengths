module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1768
public import DistinctCycleLengths.V2K14MidShape041
public import DistinctCycleLengths.V2K14GroupEvidence1769
public import DistinctCycleLengths.V2K14MidShape024
public import DistinctCycleLengths.V2K14GroupEvidence1770
public import DistinctCycleLengths.V2K14GroupEvidence1771
public import DistinctCycleLengths.V2K14GroupEvidence1772
public import DistinctCycleLengths.V2K14GroupEvidence1773
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence1774
public import DistinctCycleLengths.V2K14GroupEvidence1775

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1768 : RowHistogram (V2K14MovingAffine13.part13[0]) := by
  let r := V2K14MovingAffine13.part13[0]
  let s := MidSpectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1768.groups R1768.strict
  · rw [show r.sourceIndex = 1812 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R1768.tape R1768.word (explicit_masks _) R1768.groups
      R1768.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1768.weights by decide +kernel]
        exact R1768.endpoints_ok) (sorted_of_strict _ R1768.strict)

theorem row1769 : RowHistogram (V2K14MovingAffine13.part13[1]) := by
  let r := V2K14MovingAffine13.part13[1]
  let s := MidSpectra.shape24
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1769.groups R1769.strict
  · rw [show r.sourceIndex = 1813 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 95 R1769.tape R1769.word (explicit_masks _) R1769.groups
      R1769.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1769.weights by decide +kernel]
        exact R1769.endpoints_ok) (sorted_of_strict _ R1769.strict)

theorem row1770 : RowHistogram (V2K14MovingAffine13.part13[2]) := by
  let r := V2K14MovingAffine13.part13[2]
  let s := MidSpectra.shape24
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1770.groups R1770.strict
  · rw [show r.sourceIndex = 1814 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 95 R1770.tape R1770.word (explicit_masks _) R1770.groups
      R1770.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1770.weights by decide +kernel]
        exact R1770.endpoints_ok) (sorted_of_strict _ R1770.strict)

theorem row1771 : RowHistogram (V2K14MovingAffine13.part13[3]) := by
  let r := V2K14MovingAffine13.part13[3]
  let s := MidSpectra.shape24
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1771.groups R1771.strict
  · rw [show r.sourceIndex = 1815 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 95 R1771.tape R1771.word (explicit_masks _) R1771.groups
      R1771.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1771.weights by decide +kernel]
        exact R1771.endpoints_ok) (sorted_of_strict _ R1771.strict)

theorem row1772 : RowHistogram (V2K14MovingAffine13.part13[4]) := by
  let r := V2K14MovingAffine13.part13[4]
  let s := MidSpectra.shape24
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1772.groups R1772.strict
  · rw [show r.sourceIndex = 1816 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 95 R1772.tape R1772.word (explicit_masks _) R1772.groups
      R1772.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1772.weights by decide +kernel]
        exact R1772.endpoints_ok) (sorted_of_strict _ R1772.strict)

theorem row1773 : RowHistogram (V2K14MovingAffine13.part13[5]) := by
  let r := V2K14MovingAffine13.part13[5]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1773.groups R1773.strict
  · rw [show r.sourceIndex = 1817 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1773.tape R1773.word (explicit_masks _) R1773.groups
      R1773.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1773.weights by decide +kernel]
        exact R1773.endpoints_ok) (sorted_of_strict _ R1773.strict)

theorem row1774 : RowHistogram (V2K14MovingAffine13.part13[6]) := by
  let r := V2K14MovingAffine13.part13[6]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1774.groups R1774.strict
  · rw [show r.sourceIndex = 1818 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1774.tape R1774.word (explicit_masks _) R1774.groups
      R1774.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1774.weights by decide +kernel]
        exact R1774.endpoints_ok) (sorted_of_strict _ R1774.strict)

theorem row1775 : RowHistogram (V2K14MovingAffine13.part13[7]) := by
  let r := V2K14MovingAffine13.part13[7]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1775.groups R1775.strict
  · rw [show r.sourceIndex = 1819 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1775.tape R1775.word (explicit_masks _) R1775.groups
      R1775.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1775.weights by decide +kernel]
        exact R1775.endpoints_ok) (sorted_of_strict _ R1775.strict)

theorem V2K14GroupRows221_covered : ∀ r ∈ V2K14MovingAffine13.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1768
  · exact row1769
  · exact row1770
  · exact row1771
  · exact row1772
  · exact row1773
  · exact row1774
  · exact row1775

end DistinctCycleLengths.V2K14Moving.GroupChecks
