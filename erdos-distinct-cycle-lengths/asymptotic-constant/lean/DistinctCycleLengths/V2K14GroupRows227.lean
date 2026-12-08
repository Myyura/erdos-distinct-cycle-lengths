module
public import DistinctCycleLengths.V2K14MovingAffine14
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1816
public import DistinctCycleLengths.V2K14MidShape110
public import DistinctCycleLengths.V2K14GroupEvidence1817
public import DistinctCycleLengths.V2K14GroupEvidence1818
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence1819
public import DistinctCycleLengths.V2K14GroupEvidence1820
public import DistinctCycleLengths.V2K14GroupEvidence1821
public import DistinctCycleLengths.V2K14GroupEvidence1822
public import DistinctCycleLengths.V2K14GroupEvidence1823

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1816 : RowHistogram (V2K14MovingAffine14.part3[0]) := by
  let r := V2K14MovingAffine14.part3[0]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1816.groups R1816.strict
  · rw [show r.sourceIndex = 1860 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R1816.tape R1816.word (explicit_masks _) R1816.groups
      R1816.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1816.weights by decide +kernel]
        exact R1816.endpoints_ok) (sorted_of_strict _ R1816.strict)

theorem row1817 : RowHistogram (V2K14MovingAffine14.part3[1]) := by
  let r := V2K14MovingAffine14.part3[1]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1817.groups R1817.strict
  · rw [show r.sourceIndex = 1861 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R1817.tape R1817.word (explicit_masks _) R1817.groups
      R1817.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1817.weights by decide +kernel]
        exact R1817.endpoints_ok) (sorted_of_strict _ R1817.strict)

theorem row1818 : RowHistogram (V2K14MovingAffine14.part3[2]) := by
  let r := V2K14MovingAffine14.part3[2]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1818.groups R1818.strict
  · rw [show r.sourceIndex = 1862 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1818.tape R1818.word (explicit_masks _) R1818.groups
      R1818.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1818.weights by decide +kernel]
        exact R1818.endpoints_ok) (sorted_of_strict _ R1818.strict)

theorem row1819 : RowHistogram (V2K14MovingAffine14.part3[3]) := by
  let r := V2K14MovingAffine14.part3[3]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1819.groups R1819.strict
  · rw [show r.sourceIndex = 1863 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1819.tape R1819.word (explicit_masks _) R1819.groups
      R1819.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1819.weights by decide +kernel]
        exact R1819.endpoints_ok) (sorted_of_strict _ R1819.strict)

theorem row1820 : RowHistogram (V2K14MovingAffine14.part3[4]) := by
  let r := V2K14MovingAffine14.part3[4]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1820.groups R1820.strict
  · rw [show r.sourceIndex = 1864 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1820.tape R1820.word (explicit_masks _) R1820.groups
      R1820.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1820.weights by decide +kernel]
        exact R1820.endpoints_ok) (sorted_of_strict _ R1820.strict)

theorem row1821 : RowHistogram (V2K14MovingAffine14.part3[5]) := by
  let r := V2K14MovingAffine14.part3[5]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1821.groups R1821.strict
  · rw [show r.sourceIndex = 1865 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1821.tape R1821.word (explicit_masks _) R1821.groups
      R1821.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1821.weights by decide +kernel]
        exact R1821.endpoints_ok) (sorted_of_strict _ R1821.strict)

theorem row1822 : RowHistogram (V2K14MovingAffine14.part3[6]) := by
  let r := V2K14MovingAffine14.part3[6]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1822.groups R1822.strict
  · rw [show r.sourceIndex = 1866 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1822.tape R1822.word (explicit_masks _) R1822.groups
      R1822.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1822.weights by decide +kernel]
        exact R1822.endpoints_ok) (sorted_of_strict _ R1822.strict)

theorem row1823 : RowHistogram (V2K14MovingAffine14.part3[7]) := by
  let r := V2K14MovingAffine14.part3[7]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1823.groups R1823.strict
  · rw [show r.sourceIndex = 1867 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1823.tape R1823.word (explicit_masks _) R1823.groups
      R1823.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1823.weights by decide +kernel]
        exact R1823.endpoints_ok) (sorted_of_strict _ R1823.strict)

theorem V2K14GroupRows227_covered : ∀ r ∈ V2K14MovingAffine14.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1816
  · exact row1817
  · exact row1818
  · exact row1819
  · exact row1820
  · exact row1821
  · exact row1822
  · exact row1823

end DistinctCycleLengths.V2K14Moving.GroupChecks
