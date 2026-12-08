module
public import DistinctCycleLengths.V2K14MovingAffine14
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1896
public import DistinctCycleLengths.V2K14MidShape061
public import DistinctCycleLengths.V2K14GroupEvidence1897
public import DistinctCycleLengths.V2K14GroupEvidence1898
public import DistinctCycleLengths.V2K14MidShape077
public import DistinctCycleLengths.V2K14GroupEvidence1899
public import DistinctCycleLengths.V2K14MidShape003
public import DistinctCycleLengths.V2K14GroupEvidence1900
public import DistinctCycleLengths.V2K14GroupEvidence1901
public import DistinctCycleLengths.V2K14MidShape021
public import DistinctCycleLengths.V2K14GroupEvidence1902
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14GroupEvidence1903

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1896 : RowHistogram (V2K14MovingAffine14.part13[0]) := by
  let r := V2K14MovingAffine14.part13[0]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1896.groups R1896.strict
  · rw [show r.sourceIndex = 1940 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R1896.tape R1896.word (explicit_masks _) R1896.groups
      R1896.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1896.weights by decide +kernel]
        exact R1896.endpoints_ok) (sorted_of_strict _ R1896.strict)

theorem row1897 : RowHistogram (V2K14MovingAffine14.part13[1]) := by
  let r := V2K14MovingAffine14.part13[1]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1897.groups R1897.strict
  · rw [show r.sourceIndex = 1941 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R1897.tape R1897.word (explicit_masks _) R1897.groups
      R1897.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1897.weights by decide +kernel]
        exact R1897.endpoints_ok) (sorted_of_strict _ R1897.strict)

theorem row1898 : RowHistogram (V2K14MovingAffine14.part13[2]) := by
  let r := V2K14MovingAffine14.part13[2]
  let s := MidSpectra.shape77
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1898.groups R1898.strict
  · rw [show r.sourceIndex = 1942 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R1898.tape R1898.word (explicit_masks _) R1898.groups
      R1898.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1898.weights by decide +kernel]
        exact R1898.endpoints_ok) (sorted_of_strict _ R1898.strict)

theorem row1899 : RowHistogram (V2K14MovingAffine14.part13[3]) := by
  let r := V2K14MovingAffine14.part13[3]
  let s := MidSpectra.shape3
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1899.groups R1899.strict
  · rw [show r.sourceIndex = 1943 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1899.tape R1899.word (explicit_masks _) R1899.groups
      R1899.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1899.weights by decide +kernel]
        exact R1899.endpoints_ok) (sorted_of_strict _ R1899.strict)

theorem row1900 : RowHistogram (V2K14MovingAffine14.part13[4]) := by
  let r := V2K14MovingAffine14.part13[4]
  let s := MidSpectra.shape3
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1900.groups R1900.strict
  · rw [show r.sourceIndex = 1944 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1900.tape R1900.word (explicit_masks _) R1900.groups
      R1900.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1900.weights by decide +kernel]
        exact R1900.endpoints_ok) (sorted_of_strict _ R1900.strict)

theorem row1901 : RowHistogram (V2K14MovingAffine14.part13[5]) := by
  let r := V2K14MovingAffine14.part13[5]
  let s := MidSpectra.shape21
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1901.groups R1901.strict
  · rw [show r.sourceIndex = 1945 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1901.tape R1901.word (explicit_masks _) R1901.groups
      R1901.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1901.weights by decide +kernel]
        exact R1901.endpoints_ok) (sorted_of_strict _ R1901.strict)

theorem row1902 : RowHistogram (V2K14MovingAffine14.part13[6]) := by
  let r := V2K14MovingAffine14.part13[6]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1902.groups R1902.strict
  · rw [show r.sourceIndex = 1946 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1902.tape R1902.word (explicit_masks _) R1902.groups
      R1902.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1902.weights by decide +kernel]
        exact R1902.endpoints_ok) (sorted_of_strict _ R1902.strict)

theorem row1903 : RowHistogram (V2K14MovingAffine14.part13[7]) := by
  let r := V2K14MovingAffine14.part13[7]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1903.groups R1903.strict
  · rw [show r.sourceIndex = 1947 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1903.tape R1903.word (explicit_masks _) R1903.groups
      R1903.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1903.weights by decide +kernel]
        exact R1903.endpoints_ok) (sorted_of_strict _ R1903.strict)

theorem V2K14GroupRows237_covered : ∀ r ∈ V2K14MovingAffine14.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1896
  · exact row1897
  · exact row1898
  · exact row1899
  · exact row1900
  · exact row1901
  · exact row1902
  · exact row1903

end DistinctCycleLengths.V2K14Moving.GroupChecks
