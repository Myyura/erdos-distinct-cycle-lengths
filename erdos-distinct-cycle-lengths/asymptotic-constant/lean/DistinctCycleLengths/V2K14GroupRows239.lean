module
public import DistinctCycleLengths.V2K14MovingAffine14
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1912
public import DistinctCycleLengths.V2K14MidShape105
public import DistinctCycleLengths.V2K14GroupEvidence1913
public import DistinctCycleLengths.V2K14GroupEvidence1914
public import DistinctCycleLengths.V2K14MidShape056
public import DistinctCycleLengths.V2K14GroupEvidence1915
public import DistinctCycleLengths.V2K14GroupEvidence1916
public import DistinctCycleLengths.V2K14MidShape072
public import DistinctCycleLengths.V2K14GroupEvidence1917
public import DistinctCycleLengths.V2K14MidShape001
public import DistinctCycleLengths.V2K14GroupEvidence1918
public import DistinctCycleLengths.V2K14MidShape031
public import DistinctCycleLengths.V2K14GroupEvidence1919
public import DistinctCycleLengths.V2K14MidShape127

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1912 : RowHistogram (V2K14MovingAffine14.part15[0]) := by
  let r := V2K14MovingAffine14.part15[0]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1912.groups R1912.strict
  · rw [show r.sourceIndex = 1956 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R1912.tape R1912.word (explicit_masks _) R1912.groups
      R1912.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1912.weights by decide +kernel]
        exact R1912.endpoints_ok) (sorted_of_strict _ R1912.strict)

theorem row1913 : RowHistogram (V2K14MovingAffine14.part15[1]) := by
  let r := V2K14MovingAffine14.part15[1]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1913.groups R1913.strict
  · rw [show r.sourceIndex = 1957 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R1913.tape R1913.word (explicit_masks _) R1913.groups
      R1913.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1913.weights by decide +kernel]
        exact R1913.endpoints_ok) (sorted_of_strict _ R1913.strict)

theorem row1914 : RowHistogram (V2K14MovingAffine14.part15[2]) := by
  let r := V2K14MovingAffine14.part15[2]
  let s := MidSpectra.shape56
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1914.groups R1914.strict
  · rw [show r.sourceIndex = 1958 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 209 R1914.tape R1914.word (explicit_masks _) R1914.groups
      R1914.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1914.weights by decide +kernel]
        exact R1914.endpoints_ok) (sorted_of_strict _ R1914.strict)

theorem row1915 : RowHistogram (V2K14MovingAffine14.part15[3]) := by
  let r := V2K14MovingAffine14.part15[3]
  let s := MidSpectra.shape56
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1915.groups R1915.strict
  · rw [show r.sourceIndex = 1959 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 209 R1915.tape R1915.word (explicit_masks _) R1915.groups
      R1915.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1915.weights by decide +kernel]
        exact R1915.endpoints_ok) (sorted_of_strict _ R1915.strict)

theorem row1916 : RowHistogram (V2K14MovingAffine14.part15[4]) := by
  let r := V2K14MovingAffine14.part15[4]
  let s := MidSpectra.shape72
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1916.groups R1916.strict
  · rw [show r.sourceIndex = 1960 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 194 R1916.tape R1916.word (explicit_masks _) R1916.groups
      R1916.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1916.weights by decide +kernel]
        exact R1916.endpoints_ok) (sorted_of_strict _ R1916.strict)

theorem row1917 : RowHistogram (V2K14MovingAffine14.part15[5]) := by
  let r := V2K14MovingAffine14.part15[5]
  let s := MidSpectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1917.groups R1917.strict
  · rw [show r.sourceIndex = 1961 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1917.tape R1917.word (explicit_masks _) R1917.groups
      R1917.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1917.weights by decide +kernel]
        exact R1917.endpoints_ok) (sorted_of_strict _ R1917.strict)

theorem row1918 : RowHistogram (V2K14MovingAffine14.part15[6]) := by
  let r := V2K14MovingAffine14.part15[6]
  let s := MidSpectra.shape31
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1918.groups R1918.strict
  · rw [show r.sourceIndex = 1962 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1918.tape R1918.word (explicit_masks _) R1918.groups
      R1918.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1918.weights by decide +kernel]
        exact R1918.endpoints_ok) (sorted_of_strict _ R1918.strict)

theorem row1919 : RowHistogram (V2K14MovingAffine14.part15[7]) := by
  let r := V2K14MovingAffine14.part15[7]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1919.groups R1919.strict
  · rw [show r.sourceIndex = 1963 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1919.tape R1919.word (explicit_masks _) R1919.groups
      R1919.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1919.weights by decide +kernel]
        exact R1919.endpoints_ok) (sorted_of_strict _ R1919.strict)

theorem V2K14GroupRows239_covered : ∀ r ∈ V2K14MovingAffine14.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1912
  · exact row1913
  · exact row1914
  · exact row1915
  · exact row1916
  · exact row1917
  · exact row1918
  · exact row1919

end DistinctCycleLengths.V2K14Moving.GroupChecks
