module
public import DistinctCycleLengths.V2K14MovingAffine14
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1856
public import DistinctCycleLengths.V2K14MidShape110
public import DistinctCycleLengths.V2K14GroupEvidence1857
public import DistinctCycleLengths.V2K14GroupEvidence1858
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence1859
public import DistinctCycleLengths.V2K14GroupEvidence1860
public import DistinctCycleLengths.V2K14MidShape071
public import DistinctCycleLengths.V2K14GroupEvidence1861
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14GroupEvidence1862
public import DistinctCycleLengths.V2K14GroupEvidence1863

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1856 : RowHistogram (V2K14MovingAffine14.part8[0]) := by
  let r := V2K14MovingAffine14.part8[0]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1856.groups R1856.strict
  · rw [show r.sourceIndex = 1900 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R1856.tape R1856.word (explicit_masks _) R1856.groups
      R1856.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1856.weights by decide +kernel]
        exact R1856.endpoints_ok) (sorted_of_strict _ R1856.strict)

theorem row1857 : RowHistogram (V2K14MovingAffine14.part8[1]) := by
  let r := V2K14MovingAffine14.part8[1]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1857.groups R1857.strict
  · rw [show r.sourceIndex = 1901 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R1857.tape R1857.word (explicit_masks _) R1857.groups
      R1857.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1857.weights by decide +kernel]
        exact R1857.endpoints_ok) (sorted_of_strict _ R1857.strict)

theorem row1858 : RowHistogram (V2K14MovingAffine14.part8[2]) := by
  let r := V2K14MovingAffine14.part8[2]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1858.groups R1858.strict
  · rw [show r.sourceIndex = 1902 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1858.tape R1858.word (explicit_masks _) R1858.groups
      R1858.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1858.weights by decide +kernel]
        exact R1858.endpoints_ok) (sorted_of_strict _ R1858.strict)

theorem row1859 : RowHistogram (V2K14MovingAffine14.part8[3]) := by
  let r := V2K14MovingAffine14.part8[3]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1859.groups R1859.strict
  · rw [show r.sourceIndex = 1903 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1859.tape R1859.word (explicit_masks _) R1859.groups
      R1859.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1859.weights by decide +kernel]
        exact R1859.endpoints_ok) (sorted_of_strict _ R1859.strict)

theorem row1860 : RowHistogram (V2K14MovingAffine14.part8[4]) := by
  let r := V2K14MovingAffine14.part8[4]
  let s := MidSpectra.shape71
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1860.groups R1860.strict
  · rw [show r.sourceIndex = 1904 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R1860.tape R1860.word (explicit_masks _) R1860.groups
      R1860.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1860.weights by decide +kernel]
        exact R1860.endpoints_ok) (sorted_of_strict _ R1860.strict)

theorem row1861 : RowHistogram (V2K14MovingAffine14.part8[5]) := by
  let r := V2K14MovingAffine14.part8[5]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1861.groups R1861.strict
  · rw [show r.sourceIndex = 1905 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1861.tape R1861.word (explicit_masks _) R1861.groups
      R1861.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1861.weights by decide +kernel]
        exact R1861.endpoints_ok) (sorted_of_strict _ R1861.strict)

theorem row1862 : RowHistogram (V2K14MovingAffine14.part8[6]) := by
  let r := V2K14MovingAffine14.part8[6]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1862.groups R1862.strict
  · rw [show r.sourceIndex = 1906 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R1862.tape R1862.word (explicit_masks _) R1862.groups
      R1862.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1862.weights by decide +kernel]
        exact R1862.endpoints_ok) (sorted_of_strict _ R1862.strict)

theorem row1863 : RowHistogram (V2K14MovingAffine14.part8[7]) := by
  let r := V2K14MovingAffine14.part8[7]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1863.groups R1863.strict
  · rw [show r.sourceIndex = 1907 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1863.tape R1863.word (explicit_masks _) R1863.groups
      R1863.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1863.weights by decide +kernel]
        exact R1863.endpoints_ok) (sorted_of_strict _ R1863.strict)

theorem V2K14GroupRows232_covered : ∀ r ∈ V2K14MovingAffine14.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1856
  · exact row1857
  · exact row1858
  · exact row1859
  · exact row1860
  · exact row1861
  · exact row1862
  · exact row1863

end DistinctCycleLengths.V2K14Moving.GroupChecks
