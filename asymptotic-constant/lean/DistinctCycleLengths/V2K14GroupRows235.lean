module
public import DistinctCycleLengths.V2K14MovingAffine14
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1880
public import DistinctCycleLengths.V2K14MidShape041
public import DistinctCycleLengths.V2K14GroupEvidence1881
public import DistinctCycleLengths.V2K14GroupEvidence1882
public import DistinctCycleLengths.V2K14MidShape039
public import DistinctCycleLengths.V2K14GroupEvidence1883
public import DistinctCycleLengths.V2K14GroupEvidence1884
public import DistinctCycleLengths.V2K14GroupEvidence1885
public import DistinctCycleLengths.V2K14GroupEvidence1886
public import DistinctCycleLengths.V2K14GroupEvidence1887
public import DistinctCycleLengths.V2K14MidShape049

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1880 : RowHistogram (V2K14MovingAffine14.part11[0]) := by
  let r := V2K14MovingAffine14.part11[0]
  let s := MidSpectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1880.groups R1880.strict
  · rw [show r.sourceIndex = 1924 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R1880.tape R1880.word (explicit_masks _) R1880.groups
      R1880.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1880.weights by decide +kernel]
        exact R1880.endpoints_ok) (sorted_of_strict _ R1880.strict)

theorem row1881 : RowHistogram (V2K14MovingAffine14.part11[1]) := by
  let r := V2K14MovingAffine14.part11[1]
  let s := MidSpectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1881.groups R1881.strict
  · rw [show r.sourceIndex = 1925 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R1881.tape R1881.word (explicit_masks _) R1881.groups
      R1881.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1881.weights by decide +kernel]
        exact R1881.endpoints_ok) (sorted_of_strict _ R1881.strict)

theorem row1882 : RowHistogram (V2K14MovingAffine14.part11[2]) := by
  let r := V2K14MovingAffine14.part11[2]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1882.groups R1882.strict
  · rw [show r.sourceIndex = 1926 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R1882.tape R1882.word (explicit_masks _) R1882.groups
      R1882.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1882.weights by decide +kernel]
        exact R1882.endpoints_ok) (sorted_of_strict _ R1882.strict)

theorem row1883 : RowHistogram (V2K14MovingAffine14.part11[3]) := by
  let r := V2K14MovingAffine14.part11[3]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1883.groups R1883.strict
  · rw [show r.sourceIndex = 1927 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R1883.tape R1883.word (explicit_masks _) R1883.groups
      R1883.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1883.weights by decide +kernel]
        exact R1883.endpoints_ok) (sorted_of_strict _ R1883.strict)

theorem row1884 : RowHistogram (V2K14MovingAffine14.part11[4]) := by
  let r := V2K14MovingAffine14.part11[4]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1884.groups R1884.strict
  · rw [show r.sourceIndex = 1928 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R1884.tape R1884.word (explicit_masks _) R1884.groups
      R1884.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1884.weights by decide +kernel]
        exact R1884.endpoints_ok) (sorted_of_strict _ R1884.strict)

theorem row1885 : RowHistogram (V2K14MovingAffine14.part11[5]) := by
  let r := V2K14MovingAffine14.part11[5]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1885.groups R1885.strict
  · rw [show r.sourceIndex = 1929 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R1885.tape R1885.word (explicit_masks _) R1885.groups
      R1885.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1885.weights by decide +kernel]
        exact R1885.endpoints_ok) (sorted_of_strict _ R1885.strict)

theorem row1886 : RowHistogram (V2K14MovingAffine14.part11[6]) := by
  let r := V2K14MovingAffine14.part11[6]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1886.groups R1886.strict
  · rw [show r.sourceIndex = 1930 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R1886.tape R1886.word (explicit_masks _) R1886.groups
      R1886.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1886.weights by decide +kernel]
        exact R1886.endpoints_ok) (sorted_of_strict _ R1886.strict)

theorem row1887 : RowHistogram (V2K14MovingAffine14.part11[7]) := by
  let r := V2K14MovingAffine14.part11[7]
  let s := MidSpectra.shape49
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1887.groups R1887.strict
  · rw [show r.sourceIndex = 1931 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 209 R1887.tape R1887.word (explicit_masks _) R1887.groups
      R1887.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1887.weights by decide +kernel]
        exact R1887.endpoints_ok) (sorted_of_strict _ R1887.strict)

theorem V2K14GroupRows235_covered : ∀ r ∈ V2K14MovingAffine14.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1880
  · exact row1881
  · exact row1882
  · exact row1883
  · exact row1884
  · exact row1885
  · exact row1886
  · exact row1887

end DistinctCycleLengths.V2K14Moving.GroupChecks
