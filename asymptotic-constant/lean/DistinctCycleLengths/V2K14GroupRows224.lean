module
public import DistinctCycleLengths.V2K14MovingAffine14
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1792
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence1793
public import DistinctCycleLengths.V2K14GroupEvidence1794
public import DistinctCycleLengths.V2K14GroupEvidence1795
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence1796
public import DistinctCycleLengths.V2K14MidShape027
public import DistinctCycleLengths.V2K14GroupEvidence1797
public import DistinctCycleLengths.V2K14GroupEvidence1798
public import DistinctCycleLengths.V2K14GroupEvidence1799

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1792 : RowHistogram (V2K14MovingAffine14.part0[0]) := by
  let r := V2K14MovingAffine14.part0[0]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1792.groups R1792.strict
  · rw [show r.sourceIndex = 1836 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1792.tape R1792.word (explicit_masks _) R1792.groups
      R1792.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1792.weights by decide +kernel]
        exact R1792.endpoints_ok) (sorted_of_strict _ R1792.strict)

theorem row1793 : RowHistogram (V2K14MovingAffine14.part0[1]) := by
  let r := V2K14MovingAffine14.part0[1]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1793.groups R1793.strict
  · rw [show r.sourceIndex = 1837 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1793.tape R1793.word (explicit_masks _) R1793.groups
      R1793.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1793.weights by decide +kernel]
        exact R1793.endpoints_ok) (sorted_of_strict _ R1793.strict)

theorem row1794 : RowHistogram (V2K14MovingAffine14.part0[2]) := by
  let r := V2K14MovingAffine14.part0[2]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1794.groups R1794.strict
  · rw [show r.sourceIndex = 1838 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1794.tape R1794.word (explicit_masks _) R1794.groups
      R1794.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1794.weights by decide +kernel]
        exact R1794.endpoints_ok) (sorted_of_strict _ R1794.strict)

theorem row1795 : RowHistogram (V2K14MovingAffine14.part0[3]) := by
  let r := V2K14MovingAffine14.part0[3]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1795.groups R1795.strict
  · rw [show r.sourceIndex = 1839 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1795.tape R1795.word (explicit_masks _) R1795.groups
      R1795.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1795.weights by decide +kernel]
        exact R1795.endpoints_ok) (sorted_of_strict _ R1795.strict)

theorem row1796 : RowHistogram (V2K14MovingAffine14.part0[4]) := by
  let r := V2K14MovingAffine14.part0[4]
  let s := MidSpectra.shape27
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1796.groups R1796.strict
  · rw [show r.sourceIndex = 1840 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 94 R1796.tape R1796.word (explicit_masks _) R1796.groups
      R1796.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1796.weights by decide +kernel]
        exact R1796.endpoints_ok) (sorted_of_strict _ R1796.strict)

theorem row1797 : RowHistogram (V2K14MovingAffine14.part0[5]) := by
  let r := V2K14MovingAffine14.part0[5]
  let s := MidSpectra.shape27
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1797.groups R1797.strict
  · rw [show r.sourceIndex = 1841 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 94 R1797.tape R1797.word (explicit_masks _) R1797.groups
      R1797.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1797.weights by decide +kernel]
        exact R1797.endpoints_ok) (sorted_of_strict _ R1797.strict)

theorem row1798 : RowHistogram (V2K14MovingAffine14.part0[6]) := by
  let r := V2K14MovingAffine14.part0[6]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1798.groups R1798.strict
  · rw [show r.sourceIndex = 1842 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1798.tape R1798.word (explicit_masks _) R1798.groups
      R1798.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1798.weights by decide +kernel]
        exact R1798.endpoints_ok) (sorted_of_strict _ R1798.strict)

theorem row1799 : RowHistogram (V2K14MovingAffine14.part0[7]) := by
  let r := V2K14MovingAffine14.part0[7]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1799.groups R1799.strict
  · rw [show r.sourceIndex = 1843 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1799.tape R1799.word (explicit_masks _) R1799.groups
      R1799.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1799.weights by decide +kernel]
        exact R1799.endpoints_ok) (sorted_of_strict _ R1799.strict)

theorem V2K14GroupRows224_covered : ∀ r ∈ V2K14MovingAffine14.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1792
  · exact row1793
  · exact row1794
  · exact row1795
  · exact row1796
  · exact row1797
  · exact row1798
  · exact row1799

end DistinctCycleLengths.V2K14Moving.GroupChecks
