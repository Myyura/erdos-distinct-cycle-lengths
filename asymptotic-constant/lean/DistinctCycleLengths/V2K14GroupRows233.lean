module
public import DistinctCycleLengths.V2K14MovingAffine14
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1864
public import DistinctCycleLengths.V2K14MidShape041
public import DistinctCycleLengths.V2K14GroupEvidence1865
public import DistinctCycleLengths.V2K14GroupEvidence1866
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence1867
public import DistinctCycleLengths.V2K14MidShape010
public import DistinctCycleLengths.V2K14GroupEvidence1868
public import DistinctCycleLengths.V2K14MidShape110
public import DistinctCycleLengths.V2K14GroupEvidence1869
public import DistinctCycleLengths.V2K14GroupEvidence1870
public import DistinctCycleLengths.V2K14GroupEvidence1871

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1864 : RowHistogram (V2K14MovingAffine14.part9[0]) := by
  let r := V2K14MovingAffine14.part9[0]
  let s := MidSpectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1864.groups R1864.strict
  · rw [show r.sourceIndex = 1908 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R1864.tape R1864.word (explicit_masks _) R1864.groups
      R1864.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1864.weights by decide +kernel]
        exact R1864.endpoints_ok) (sorted_of_strict _ R1864.strict)

theorem row1865 : RowHistogram (V2K14MovingAffine14.part9[1]) := by
  let r := V2K14MovingAffine14.part9[1]
  let s := MidSpectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1865.groups R1865.strict
  · rw [show r.sourceIndex = 1909 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R1865.tape R1865.word (explicit_masks _) R1865.groups
      R1865.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1865.weights by decide +kernel]
        exact R1865.endpoints_ok) (sorted_of_strict _ R1865.strict)

theorem row1866 : RowHistogram (V2K14MovingAffine14.part9[2]) := by
  let r := V2K14MovingAffine14.part9[2]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1866.groups R1866.strict
  · rw [show r.sourceIndex = 1910 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1866.tape R1866.word (explicit_masks _) R1866.groups
      R1866.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1866.weights by decide +kernel]
        exact R1866.endpoints_ok) (sorted_of_strict _ R1866.strict)

theorem row1867 : RowHistogram (V2K14MovingAffine14.part9[3]) := by
  let r := V2K14MovingAffine14.part9[3]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1867.groups R1867.strict
  · rw [show r.sourceIndex = 1911 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1867.tape R1867.word (explicit_masks _) R1867.groups
      R1867.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1867.weights by decide +kernel]
        exact R1867.endpoints_ok) (sorted_of_strict _ R1867.strict)

theorem row1868 : RowHistogram (V2K14MovingAffine14.part9[4]) := by
  let r := V2K14MovingAffine14.part9[4]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1868.groups R1868.strict
  · rw [show r.sourceIndex = 1912 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R1868.tape R1868.word (explicit_masks _) R1868.groups
      R1868.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1868.weights by decide +kernel]
        exact R1868.endpoints_ok) (sorted_of_strict _ R1868.strict)

theorem row1869 : RowHistogram (V2K14MovingAffine14.part9[5]) := by
  let r := V2K14MovingAffine14.part9[5]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1869.groups R1869.strict
  · rw [show r.sourceIndex = 1913 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R1869.tape R1869.word (explicit_masks _) R1869.groups
      R1869.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1869.weights by decide +kernel]
        exact R1869.endpoints_ok) (sorted_of_strict _ R1869.strict)

theorem row1870 : RowHistogram (V2K14MovingAffine14.part9[6]) := by
  let r := V2K14MovingAffine14.part9[6]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1870.groups R1870.strict
  · rw [show r.sourceIndex = 1914 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R1870.tape R1870.word (explicit_masks _) R1870.groups
      R1870.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1870.weights by decide +kernel]
        exact R1870.endpoints_ok) (sorted_of_strict _ R1870.strict)

theorem row1871 : RowHistogram (V2K14MovingAffine14.part9[7]) := by
  let r := V2K14MovingAffine14.part9[7]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1871.groups R1871.strict
  · rw [show r.sourceIndex = 1915 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R1871.tape R1871.word (explicit_masks _) R1871.groups
      R1871.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1871.weights by decide +kernel]
        exact R1871.endpoints_ok) (sorted_of_strict _ R1871.strict)

theorem V2K14GroupRows233_covered : ∀ r ∈ V2K14MovingAffine14.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1864
  · exact row1865
  · exact row1866
  · exact row1867
  · exact row1868
  · exact row1869
  · exact row1870
  · exact row1871

end DistinctCycleLengths.V2K14Moving.GroupChecks
