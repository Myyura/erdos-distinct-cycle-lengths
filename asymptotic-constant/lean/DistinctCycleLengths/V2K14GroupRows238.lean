module
public import DistinctCycleLengths.V2K14MovingAffine14
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1904
public import DistinctCycleLengths.V2K14MidShape050
public import DistinctCycleLengths.V2K14GroupEvidence1905
public import DistinctCycleLengths.V2K14MidShape045
public import DistinctCycleLengths.V2K14GroupEvidence1906
public import DistinctCycleLengths.V2K14MidShape089
public import DistinctCycleLengths.V2K14GroupEvidence1907
public import DistinctCycleLengths.V2K14MidShape005
public import DistinctCycleLengths.V2K14GroupEvidence1908
public import DistinctCycleLengths.V2K14MidShape006
public import DistinctCycleLengths.V2K14GroupEvidence1909
public import DistinctCycleLengths.V2K14MidShape000
public import DistinctCycleLengths.V2K14GroupEvidence1910
public import DistinctCycleLengths.V2K14MidShape016
public import DistinctCycleLengths.V2K14GroupEvidence1911
public import DistinctCycleLengths.V2K14MidShape105

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1904 : RowHistogram (V2K14MovingAffine14.part14[0]) := by
  let r := V2K14MovingAffine14.part14[0]
  let s := MidSpectra.shape50
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1904.groups R1904.strict
  · rw [show r.sourceIndex = 1948 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 206 R1904.tape R1904.word (explicit_masks _) R1904.groups
      R1904.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1904.weights by decide +kernel]
        exact R1904.endpoints_ok) (sorted_of_strict _ R1904.strict)

theorem row1905 : RowHistogram (V2K14MovingAffine14.part14[1]) := by
  let r := V2K14MovingAffine14.part14[1]
  let s := MidSpectra.shape45
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1905.groups R1905.strict
  · rw [show r.sourceIndex = 1949 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R1905.tape R1905.word (explicit_masks _) R1905.groups
      R1905.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1905.weights by decide +kernel]
        exact R1905.endpoints_ok) (sorted_of_strict _ R1905.strict)

theorem row1906 : RowHistogram (V2K14MovingAffine14.part14[2]) := by
  let r := V2K14MovingAffine14.part14[2]
  let s := MidSpectra.shape89
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1906.groups R1906.strict
  · rw [show r.sourceIndex = 1950 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 199 R1906.tape R1906.word (explicit_masks _) R1906.groups
      R1906.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1906.weights by decide +kernel]
        exact R1906.endpoints_ok) (sorted_of_strict _ R1906.strict)

theorem row1907 : RowHistogram (V2K14MovingAffine14.part14[3]) := by
  let r := V2K14MovingAffine14.part14[3]
  let s := MidSpectra.shape5
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1907.groups R1907.strict
  · rw [show r.sourceIndex = 1951 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1907.tape R1907.word (explicit_masks _) R1907.groups
      R1907.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1907.weights by decide +kernel]
        exact R1907.endpoints_ok) (sorted_of_strict _ R1907.strict)

theorem row1908 : RowHistogram (V2K14MovingAffine14.part14[4]) := by
  let r := V2K14MovingAffine14.part14[4]
  let s := MidSpectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1908.groups R1908.strict
  · rw [show r.sourceIndex = 1952 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1908.tape R1908.word (explicit_masks _) R1908.groups
      R1908.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1908.weights by decide +kernel]
        exact R1908.endpoints_ok) (sorted_of_strict _ R1908.strict)

theorem row1909 : RowHistogram (V2K14MovingAffine14.part14[5]) := by
  let r := V2K14MovingAffine14.part14[5]
  let s := MidSpectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1909.groups R1909.strict
  · rw [show r.sourceIndex = 1953 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1909.tape R1909.word (explicit_masks _) R1909.groups
      R1909.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1909.weights by decide +kernel]
        exact R1909.endpoints_ok) (sorted_of_strict _ R1909.strict)

theorem row1910 : RowHistogram (V2K14MovingAffine14.part14[6]) := by
  let r := V2K14MovingAffine14.part14[6]
  let s := MidSpectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1910.groups R1910.strict
  · rw [show r.sourceIndex = 1954 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1910.tape R1910.word (explicit_masks _) R1910.groups
      R1910.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1910.weights by decide +kernel]
        exact R1910.endpoints_ok) (sorted_of_strict _ R1910.strict)

theorem row1911 : RowHistogram (V2K14MovingAffine14.part14[7]) := by
  let r := V2K14MovingAffine14.part14[7]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1911.groups R1911.strict
  · rw [show r.sourceIndex = 1955 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R1911.tape R1911.word (explicit_masks _) R1911.groups
      R1911.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1911.weights by decide +kernel]
        exact R1911.endpoints_ok) (sorted_of_strict _ R1911.strict)

theorem V2K14GroupRows238_covered : ∀ r ∈ V2K14MovingAffine14.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1904
  · exact row1905
  · exact row1906
  · exact row1907
  · exact row1908
  · exact row1909
  · exact row1910
  · exact row1911

end DistinctCycleLengths.V2K14Moving.GroupChecks
