module
public import DistinctCycleLengths.V2K14MovingAffine14
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1848
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence1849
public import DistinctCycleLengths.V2K14GroupEvidence1850
public import DistinctCycleLengths.V2K14GroupEvidence1851
public import DistinctCycleLengths.V2K14MidShape110
public import DistinctCycleLengths.V2K14GroupEvidence1852
public import DistinctCycleLengths.V2K14GroupEvidence1853
public import DistinctCycleLengths.V2K14GroupEvidence1854
public import DistinctCycleLengths.V2K14GroupEvidence1855

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1848 : RowHistogram (V2K14MovingAffine14.part7[0]) := by
  let r := V2K14MovingAffine14.part7[0]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1848.groups R1848.strict
  · rw [show r.sourceIndex = 1892 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1848.tape R1848.word (explicit_masks _) R1848.groups
      R1848.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1848.weights by decide +kernel]
        exact R1848.endpoints_ok) (sorted_of_strict _ R1848.strict)

theorem row1849 : RowHistogram (V2K14MovingAffine14.part7[1]) := by
  let r := V2K14MovingAffine14.part7[1]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1849.groups R1849.strict
  · rw [show r.sourceIndex = 1893 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1849.tape R1849.word (explicit_masks _) R1849.groups
      R1849.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1849.weights by decide +kernel]
        exact R1849.endpoints_ok) (sorted_of_strict _ R1849.strict)

theorem row1850 : RowHistogram (V2K14MovingAffine14.part7[2]) := by
  let r := V2K14MovingAffine14.part7[2]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1850.groups R1850.strict
  · rw [show r.sourceIndex = 1894 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1850.tape R1850.word (explicit_masks _) R1850.groups
      R1850.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1850.weights by decide +kernel]
        exact R1850.endpoints_ok) (sorted_of_strict _ R1850.strict)

theorem row1851 : RowHistogram (V2K14MovingAffine14.part7[3]) := by
  let r := V2K14MovingAffine14.part7[3]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1851.groups R1851.strict
  · rw [show r.sourceIndex = 1895 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R1851.tape R1851.word (explicit_masks _) R1851.groups
      R1851.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1851.weights by decide +kernel]
        exact R1851.endpoints_ok) (sorted_of_strict _ R1851.strict)

theorem row1852 : RowHistogram (V2K14MovingAffine14.part7[4]) := by
  let r := V2K14MovingAffine14.part7[4]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1852.groups R1852.strict
  · rw [show r.sourceIndex = 1896 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1852.tape R1852.word (explicit_masks _) R1852.groups
      R1852.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1852.weights by decide +kernel]
        exact R1852.endpoints_ok) (sorted_of_strict _ R1852.strict)

theorem row1853 : RowHistogram (V2K14MovingAffine14.part7[5]) := by
  let r := V2K14MovingAffine14.part7[5]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1853.groups R1853.strict
  · rw [show r.sourceIndex = 1897 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1853.tape R1853.word (explicit_masks _) R1853.groups
      R1853.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1853.weights by decide +kernel]
        exact R1853.endpoints_ok) (sorted_of_strict _ R1853.strict)

theorem row1854 : RowHistogram (V2K14MovingAffine14.part7[6]) := by
  let r := V2K14MovingAffine14.part7[6]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1854.groups R1854.strict
  · rw [show r.sourceIndex = 1898 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1854.tape R1854.word (explicit_masks _) R1854.groups
      R1854.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1854.weights by decide +kernel]
        exact R1854.endpoints_ok) (sorted_of_strict _ R1854.strict)

theorem row1855 : RowHistogram (V2K14MovingAffine14.part7[7]) := by
  let r := V2K14MovingAffine14.part7[7]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1855.groups R1855.strict
  · rw [show r.sourceIndex = 1899 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1855.tape R1855.word (explicit_masks _) R1855.groups
      R1855.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1855.weights by decide +kernel]
        exact R1855.endpoints_ok) (sorted_of_strict _ R1855.strict)

theorem V2K14GroupRows231_covered : ∀ r ∈ V2K14MovingAffine14.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1848
  · exact row1849
  · exact row1850
  · exact row1851
  · exact row1852
  · exact row1853
  · exact row1854
  · exact row1855

end DistinctCycleLengths.V2K14Moving.GroupChecks
