module
public import DistinctCycleLengths.V2K14MovingAffine14
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1872
public import DistinctCycleLengths.V2K14MidShape110
public import DistinctCycleLengths.V2K14GroupEvidence1873
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence1874
public import DistinctCycleLengths.V2K14MidShape010
public import DistinctCycleLengths.V2K14GroupEvidence1875
public import DistinctCycleLengths.V2K14GroupEvidence1876
public import DistinctCycleLengths.V2K14GroupEvidence1877
public import DistinctCycleLengths.V2K14GroupEvidence1878
public import DistinctCycleLengths.V2K14GroupEvidence1879

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1872 : RowHistogram (V2K14MovingAffine14.part10[0]) := by
  let r := V2K14MovingAffine14.part10[0]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1872.groups R1872.strict
  · rw [show r.sourceIndex = 1916 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R1872.tape R1872.word (explicit_masks _) R1872.groups
      R1872.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1872.weights by decide +kernel]
        exact R1872.endpoints_ok) (sorted_of_strict _ R1872.strict)

theorem row1873 : RowHistogram (V2K14MovingAffine14.part10[1]) := by
  let r := V2K14MovingAffine14.part10[1]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1873.groups R1873.strict
  · rw [show r.sourceIndex = 1917 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1873.tape R1873.word (explicit_masks _) R1873.groups
      R1873.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1873.weights by decide +kernel]
        exact R1873.endpoints_ok) (sorted_of_strict _ R1873.strict)

theorem row1874 : RowHistogram (V2K14MovingAffine14.part10[2]) := by
  let r := V2K14MovingAffine14.part10[2]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1874.groups R1874.strict
  · rw [show r.sourceIndex = 1918 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1874.tape R1874.word (explicit_masks _) R1874.groups
      R1874.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1874.weights by decide +kernel]
        exact R1874.endpoints_ok) (sorted_of_strict _ R1874.strict)

theorem row1875 : RowHistogram (V2K14MovingAffine14.part10[3]) := by
  let r := V2K14MovingAffine14.part10[3]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1875.groups R1875.strict
  · rw [show r.sourceIndex = 1919 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1875.tape R1875.word (explicit_masks _) R1875.groups
      R1875.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1875.weights by decide +kernel]
        exact R1875.endpoints_ok) (sorted_of_strict _ R1875.strict)

theorem row1876 : RowHistogram (V2K14MovingAffine14.part10[4]) := by
  let r := V2K14MovingAffine14.part10[4]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1876.groups R1876.strict
  · rw [show r.sourceIndex = 1920 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1876.tape R1876.word (explicit_masks _) R1876.groups
      R1876.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1876.weights by decide +kernel]
        exact R1876.endpoints_ok) (sorted_of_strict _ R1876.strict)

theorem row1877 : RowHistogram (V2K14MovingAffine14.part10[5]) := by
  let r := V2K14MovingAffine14.part10[5]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1877.groups R1877.strict
  · rw [show r.sourceIndex = 1921 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1877.tape R1877.word (explicit_masks _) R1877.groups
      R1877.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1877.weights by decide +kernel]
        exact R1877.endpoints_ok) (sorted_of_strict _ R1877.strict)

theorem row1878 : RowHistogram (V2K14MovingAffine14.part10[6]) := by
  let r := V2K14MovingAffine14.part10[6]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1878.groups R1878.strict
  · rw [show r.sourceIndex = 1922 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1878.tape R1878.word (explicit_masks _) R1878.groups
      R1878.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1878.weights by decide +kernel]
        exact R1878.endpoints_ok) (sorted_of_strict _ R1878.strict)

theorem row1879 : RowHistogram (V2K14MovingAffine14.part10[7]) := by
  let r := V2K14MovingAffine14.part10[7]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1879.groups R1879.strict
  · rw [show r.sourceIndex = 1923 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1879.tape R1879.word (explicit_masks _) R1879.groups
      R1879.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1879.weights by decide +kernel]
        exact R1879.endpoints_ok) (sorted_of_strict _ R1879.strict)

theorem V2K14GroupRows234_covered : ∀ r ∈ V2K14MovingAffine14.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1872
  · exact row1873
  · exact row1874
  · exact row1875
  · exact row1876
  · exact row1877
  · exact row1878
  · exact row1879

end DistinctCycleLengths.V2K14Moving.GroupChecks
