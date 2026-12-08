module
public import DistinctCycleLengths.V2K14MovingAffine14
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1832
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence1833
public import DistinctCycleLengths.V2K14GroupEvidence1834
public import DistinctCycleLengths.V2K14GroupEvidence1835
public import DistinctCycleLengths.V2K14GroupEvidence1836
public import DistinctCycleLengths.V2K14GroupEvidence1837
public import DistinctCycleLengths.V2K14GroupEvidence1838
public import DistinctCycleLengths.V2K14MidShape110
public import DistinctCycleLengths.V2K14GroupEvidence1839

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1832 : RowHistogram (V2K14MovingAffine14.part5[0]) := by
  let r := V2K14MovingAffine14.part5[0]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1832.groups R1832.strict
  · rw [show r.sourceIndex = 1876 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1832.tape R1832.word (explicit_masks _) R1832.groups
      R1832.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1832.weights by decide +kernel]
        exact R1832.endpoints_ok) (sorted_of_strict _ R1832.strict)

theorem row1833 : RowHistogram (V2K14MovingAffine14.part5[1]) := by
  let r := V2K14MovingAffine14.part5[1]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1833.groups R1833.strict
  · rw [show r.sourceIndex = 1877 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1833.tape R1833.word (explicit_masks _) R1833.groups
      R1833.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1833.weights by decide +kernel]
        exact R1833.endpoints_ok) (sorted_of_strict _ R1833.strict)

theorem row1834 : RowHistogram (V2K14MovingAffine14.part5[2]) := by
  let r := V2K14MovingAffine14.part5[2]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1834.groups R1834.strict
  · rw [show r.sourceIndex = 1878 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1834.tape R1834.word (explicit_masks _) R1834.groups
      R1834.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1834.weights by decide +kernel]
        exact R1834.endpoints_ok) (sorted_of_strict _ R1834.strict)

theorem row1835 : RowHistogram (V2K14MovingAffine14.part5[3]) := by
  let r := V2K14MovingAffine14.part5[3]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1835.groups R1835.strict
  · rw [show r.sourceIndex = 1879 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1835.tape R1835.word (explicit_masks _) R1835.groups
      R1835.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1835.weights by decide +kernel]
        exact R1835.endpoints_ok) (sorted_of_strict _ R1835.strict)

theorem row1836 : RowHistogram (V2K14MovingAffine14.part5[4]) := by
  let r := V2K14MovingAffine14.part5[4]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1836.groups R1836.strict
  · rw [show r.sourceIndex = 1880 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1836.tape R1836.word (explicit_masks _) R1836.groups
      R1836.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1836.weights by decide +kernel]
        exact R1836.endpoints_ok) (sorted_of_strict _ R1836.strict)

theorem row1837 : RowHistogram (V2K14MovingAffine14.part5[5]) := by
  let r := V2K14MovingAffine14.part5[5]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1837.groups R1837.strict
  · rw [show r.sourceIndex = 1881 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1837.tape R1837.word (explicit_masks _) R1837.groups
      R1837.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1837.weights by decide +kernel]
        exact R1837.endpoints_ok) (sorted_of_strict _ R1837.strict)

theorem row1838 : RowHistogram (V2K14MovingAffine14.part5[6]) := by
  let r := V2K14MovingAffine14.part5[6]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1838.groups R1838.strict
  · rw [show r.sourceIndex = 1882 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R1838.tape R1838.word (explicit_masks _) R1838.groups
      R1838.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1838.weights by decide +kernel]
        exact R1838.endpoints_ok) (sorted_of_strict _ R1838.strict)

theorem row1839 : RowHistogram (V2K14MovingAffine14.part5[7]) := by
  let r := V2K14MovingAffine14.part5[7]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1839.groups R1839.strict
  · rw [show r.sourceIndex = 1883 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R1839.tape R1839.word (explicit_masks _) R1839.groups
      R1839.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1839.weights by decide +kernel]
        exact R1839.endpoints_ok) (sorted_of_strict _ R1839.strict)

theorem V2K14GroupRows229_covered : ∀ r ∈ V2K14MovingAffine14.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1832
  · exact row1833
  · exact row1834
  · exact row1835
  · exact row1836
  · exact row1837
  · exact row1838
  · exact row1839

end DistinctCycleLengths.V2K14Moving.GroupChecks
