module
public import DistinctCycleLengths.V2K14MovingAffine14
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1824
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence1825
public import DistinctCycleLengths.V2K14GroupEvidence1826
public import DistinctCycleLengths.V2K14GroupEvidence1827
public import DistinctCycleLengths.V2K14GroupEvidence1828
public import DistinctCycleLengths.V2K14GroupEvidence1829
public import DistinctCycleLengths.V2K14GroupEvidence1830
public import DistinctCycleLengths.V2K14GroupEvidence1831

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1824 : RowHistogram (V2K14MovingAffine14.part4[0]) := by
  let r := V2K14MovingAffine14.part4[0]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1824.groups R1824.strict
  · rw [show r.sourceIndex = 1868 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1824.tape R1824.word (explicit_masks _) R1824.groups
      R1824.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1824.weights by decide +kernel]
        exact R1824.endpoints_ok) (sorted_of_strict _ R1824.strict)

theorem row1825 : RowHistogram (V2K14MovingAffine14.part4[1]) := by
  let r := V2K14MovingAffine14.part4[1]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1825.groups R1825.strict
  · rw [show r.sourceIndex = 1869 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1825.tape R1825.word (explicit_masks _) R1825.groups
      R1825.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1825.weights by decide +kernel]
        exact R1825.endpoints_ok) (sorted_of_strict _ R1825.strict)

theorem row1826 : RowHistogram (V2K14MovingAffine14.part4[2]) := by
  let r := V2K14MovingAffine14.part4[2]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1826.groups R1826.strict
  · rw [show r.sourceIndex = 1870 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1826.tape R1826.word (explicit_masks _) R1826.groups
      R1826.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1826.weights by decide +kernel]
        exact R1826.endpoints_ok) (sorted_of_strict _ R1826.strict)

theorem row1827 : RowHistogram (V2K14MovingAffine14.part4[3]) := by
  let r := V2K14MovingAffine14.part4[3]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1827.groups R1827.strict
  · rw [show r.sourceIndex = 1871 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1827.tape R1827.word (explicit_masks _) R1827.groups
      R1827.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1827.weights by decide +kernel]
        exact R1827.endpoints_ok) (sorted_of_strict _ R1827.strict)

theorem row1828 : RowHistogram (V2K14MovingAffine14.part4[4]) := by
  let r := V2K14MovingAffine14.part4[4]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1828.groups R1828.strict
  · rw [show r.sourceIndex = 1872 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1828.tape R1828.word (explicit_masks _) R1828.groups
      R1828.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1828.weights by decide +kernel]
        exact R1828.endpoints_ok) (sorted_of_strict _ R1828.strict)

theorem row1829 : RowHistogram (V2K14MovingAffine14.part4[5]) := by
  let r := V2K14MovingAffine14.part4[5]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1829.groups R1829.strict
  · rw [show r.sourceIndex = 1873 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1829.tape R1829.word (explicit_masks _) R1829.groups
      R1829.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1829.weights by decide +kernel]
        exact R1829.endpoints_ok) (sorted_of_strict _ R1829.strict)

theorem row1830 : RowHistogram (V2K14MovingAffine14.part4[6]) := by
  let r := V2K14MovingAffine14.part4[6]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1830.groups R1830.strict
  · rw [show r.sourceIndex = 1874 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1830.tape R1830.word (explicit_masks _) R1830.groups
      R1830.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1830.weights by decide +kernel]
        exact R1830.endpoints_ok) (sorted_of_strict _ R1830.strict)

theorem row1831 : RowHistogram (V2K14MovingAffine14.part4[7]) := by
  let r := V2K14MovingAffine14.part4[7]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1831.groups R1831.strict
  · rw [show r.sourceIndex = 1875 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1831.tape R1831.word (explicit_masks _) R1831.groups
      R1831.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1831.weights by decide +kernel]
        exact R1831.endpoints_ok) (sorted_of_strict _ R1831.strict)

theorem V2K14GroupRows228_covered : ∀ r ∈ V2K14MovingAffine14.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1824
  · exact row1825
  · exact row1826
  · exact row1827
  · exact row1828
  · exact row1829
  · exact row1830
  · exact row1831

end DistinctCycleLengths.V2K14Moving.GroupChecks
