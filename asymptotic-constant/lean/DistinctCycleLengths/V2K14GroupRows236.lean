module
public import DistinctCycleLengths.V2K14MovingAffine14
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1888
public import DistinctCycleLengths.V2K14MidShape049
public import DistinctCycleLengths.V2K14GroupEvidence1889
public import DistinctCycleLengths.V2K14MidShape061
public import DistinctCycleLengths.V2K14GroupEvidence1890
public import DistinctCycleLengths.V2K14GroupEvidence1891
public import DistinctCycleLengths.V2K14GroupEvidence1892
public import DistinctCycleLengths.V2K14GroupEvidence1893
public import DistinctCycleLengths.V2K14GroupEvidence1894
public import DistinctCycleLengths.V2K14MidShape039
public import DistinctCycleLengths.V2K14GroupEvidence1895

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1888 : RowHistogram (V2K14MovingAffine14.part12[0]) := by
  let r := V2K14MovingAffine14.part12[0]
  let s := MidSpectra.shape49
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1888.groups R1888.strict
  · rw [show r.sourceIndex = 1932 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 209 R1888.tape R1888.word (explicit_masks _) R1888.groups
      R1888.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1888.weights by decide +kernel]
        exact R1888.endpoints_ok) (sorted_of_strict _ R1888.strict)

theorem row1889 : RowHistogram (V2K14MovingAffine14.part12[1]) := by
  let r := V2K14MovingAffine14.part12[1]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1889.groups R1889.strict
  · rw [show r.sourceIndex = 1933 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R1889.tape R1889.word (explicit_masks _) R1889.groups
      R1889.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1889.weights by decide +kernel]
        exact R1889.endpoints_ok) (sorted_of_strict _ R1889.strict)

theorem row1890 : RowHistogram (V2K14MovingAffine14.part12[2]) := by
  let r := V2K14MovingAffine14.part12[2]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1890.groups R1890.strict
  · rw [show r.sourceIndex = 1934 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R1890.tape R1890.word (explicit_masks _) R1890.groups
      R1890.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1890.weights by decide +kernel]
        exact R1890.endpoints_ok) (sorted_of_strict _ R1890.strict)

theorem row1891 : RowHistogram (V2K14MovingAffine14.part12[3]) := by
  let r := V2K14MovingAffine14.part12[3]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1891.groups R1891.strict
  · rw [show r.sourceIndex = 1935 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R1891.tape R1891.word (explicit_masks _) R1891.groups
      R1891.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1891.weights by decide +kernel]
        exact R1891.endpoints_ok) (sorted_of_strict _ R1891.strict)

theorem row1892 : RowHistogram (V2K14MovingAffine14.part12[4]) := by
  let r := V2K14MovingAffine14.part12[4]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1892.groups R1892.strict
  · rw [show r.sourceIndex = 1936 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R1892.tape R1892.word (explicit_masks _) R1892.groups
      R1892.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1892.weights by decide +kernel]
        exact R1892.endpoints_ok) (sorted_of_strict _ R1892.strict)

theorem row1893 : RowHistogram (V2K14MovingAffine14.part12[5]) := by
  let r := V2K14MovingAffine14.part12[5]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1893.groups R1893.strict
  · rw [show r.sourceIndex = 1937 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R1893.tape R1893.word (explicit_masks _) R1893.groups
      R1893.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1893.weights by decide +kernel]
        exact R1893.endpoints_ok) (sorted_of_strict _ R1893.strict)

theorem row1894 : RowHistogram (V2K14MovingAffine14.part12[6]) := by
  let r := V2K14MovingAffine14.part12[6]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1894.groups R1894.strict
  · rw [show r.sourceIndex = 1938 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R1894.tape R1894.word (explicit_masks _) R1894.groups
      R1894.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1894.weights by decide +kernel]
        exact R1894.endpoints_ok) (sorted_of_strict _ R1894.strict)

theorem row1895 : RowHistogram (V2K14MovingAffine14.part12[7]) := by
  let r := V2K14MovingAffine14.part12[7]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1895.groups R1895.strict
  · rw [show r.sourceIndex = 1939 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R1895.tape R1895.word (explicit_masks _) R1895.groups
      R1895.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1895.weights by decide +kernel]
        exact R1895.endpoints_ok) (sorted_of_strict _ R1895.strict)

theorem V2K14GroupRows236_covered : ∀ r ∈ V2K14MovingAffine14.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1888
  · exact row1889
  · exact row1890
  · exact row1891
  · exact row1892
  · exact row1893
  · exact row1894
  · exact row1895

end DistinctCycleLengths.V2K14Moving.GroupChecks
