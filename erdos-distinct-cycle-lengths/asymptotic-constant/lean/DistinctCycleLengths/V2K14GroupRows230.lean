module
public import DistinctCycleLengths.V2K14MovingAffine14
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1840
public import DistinctCycleLengths.V2K14MidShape110
public import DistinctCycleLengths.V2K14GroupEvidence1841
public import DistinctCycleLengths.V2K14GroupEvidence1842
public import DistinctCycleLengths.V2K14GroupEvidence1843
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence1844
public import DistinctCycleLengths.V2K14GroupEvidence1845
public import DistinctCycleLengths.V2K14GroupEvidence1846
public import DistinctCycleLengths.V2K14GroupEvidence1847

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1840 : RowHistogram (V2K14MovingAffine14.part6[0]) := by
  let r := V2K14MovingAffine14.part6[0]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1840.groups R1840.strict
  · rw [show r.sourceIndex = 1884 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R1840.tape R1840.word (explicit_masks _) R1840.groups
      R1840.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1840.weights by decide +kernel]
        exact R1840.endpoints_ok) (sorted_of_strict _ R1840.strict)

theorem row1841 : RowHistogram (V2K14MovingAffine14.part6[1]) := by
  let r := V2K14MovingAffine14.part6[1]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1841.groups R1841.strict
  · rw [show r.sourceIndex = 1885 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R1841.tape R1841.word (explicit_masks _) R1841.groups
      R1841.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1841.weights by decide +kernel]
        exact R1841.endpoints_ok) (sorted_of_strict _ R1841.strict)

theorem row1842 : RowHistogram (V2K14MovingAffine14.part6[2]) := by
  let r := V2K14MovingAffine14.part6[2]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1842.groups R1842.strict
  · rw [show r.sourceIndex = 1886 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R1842.tape R1842.word (explicit_masks _) R1842.groups
      R1842.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1842.weights by decide +kernel]
        exact R1842.endpoints_ok) (sorted_of_strict _ R1842.strict)

theorem row1843 : RowHistogram (V2K14MovingAffine14.part6[3]) := by
  let r := V2K14MovingAffine14.part6[3]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1843.groups R1843.strict
  · rw [show r.sourceIndex = 1887 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1843.tape R1843.word (explicit_masks _) R1843.groups
      R1843.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1843.weights by decide +kernel]
        exact R1843.endpoints_ok) (sorted_of_strict _ R1843.strict)

theorem row1844 : RowHistogram (V2K14MovingAffine14.part6[4]) := by
  let r := V2K14MovingAffine14.part6[4]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1844.groups R1844.strict
  · rw [show r.sourceIndex = 1888 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1844.tape R1844.word (explicit_masks _) R1844.groups
      R1844.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1844.weights by decide +kernel]
        exact R1844.endpoints_ok) (sorted_of_strict _ R1844.strict)

theorem row1845 : RowHistogram (V2K14MovingAffine14.part6[5]) := by
  let r := V2K14MovingAffine14.part6[5]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1845.groups R1845.strict
  · rw [show r.sourceIndex = 1889 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1845.tape R1845.word (explicit_masks _) R1845.groups
      R1845.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1845.weights by decide +kernel]
        exact R1845.endpoints_ok) (sorted_of_strict _ R1845.strict)

theorem row1846 : RowHistogram (V2K14MovingAffine14.part6[6]) := by
  let r := V2K14MovingAffine14.part6[6]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1846.groups R1846.strict
  · rw [show r.sourceIndex = 1890 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1846.tape R1846.word (explicit_masks _) R1846.groups
      R1846.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1846.weights by decide +kernel]
        exact R1846.endpoints_ok) (sorted_of_strict _ R1846.strict)

theorem row1847 : RowHistogram (V2K14MovingAffine14.part6[7]) := by
  let r := V2K14MovingAffine14.part6[7]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1847.groups R1847.strict
  · rw [show r.sourceIndex = 1891 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1847.tape R1847.word (explicit_masks _) R1847.groups
      R1847.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1847.weights by decide +kernel]
        exact R1847.endpoints_ok) (sorted_of_strict _ R1847.strict)

theorem V2K14GroupRows230_covered : ∀ r ∈ V2K14MovingAffine14.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1840
  · exact row1841
  · exact row1842
  · exact row1843
  · exact row1844
  · exact row1845
  · exact row1846
  · exact row1847

end DistinctCycleLengths.V2K14Moving.GroupChecks
