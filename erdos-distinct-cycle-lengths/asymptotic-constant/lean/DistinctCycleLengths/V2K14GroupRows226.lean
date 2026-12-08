module
public import DistinctCycleLengths.V2K14MovingAffine14
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1808
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence1809
public import DistinctCycleLengths.V2K14GroupEvidence1810
public import DistinctCycleLengths.V2K14GroupEvidence1811
public import DistinctCycleLengths.V2K14GroupEvidence1812
public import DistinctCycleLengths.V2K14GroupEvidence1813
public import DistinctCycleLengths.V2K14GroupEvidence1814
public import DistinctCycleLengths.V2K14GroupEvidence1815

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1808 : RowHistogram (V2K14MovingAffine14.part2[0]) := by
  let r := V2K14MovingAffine14.part2[0]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1808.groups R1808.strict
  · rw [show r.sourceIndex = 1852 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1808.tape R1808.word (explicit_masks _) R1808.groups
      R1808.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1808.weights by decide +kernel]
        exact R1808.endpoints_ok) (sorted_of_strict _ R1808.strict)

theorem row1809 : RowHistogram (V2K14MovingAffine14.part2[1]) := by
  let r := V2K14MovingAffine14.part2[1]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1809.groups R1809.strict
  · rw [show r.sourceIndex = 1853 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1809.tape R1809.word (explicit_masks _) R1809.groups
      R1809.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1809.weights by decide +kernel]
        exact R1809.endpoints_ok) (sorted_of_strict _ R1809.strict)

theorem row1810 : RowHistogram (V2K14MovingAffine14.part2[2]) := by
  let r := V2K14MovingAffine14.part2[2]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1810.groups R1810.strict
  · rw [show r.sourceIndex = 1854 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1810.tape R1810.word (explicit_masks _) R1810.groups
      R1810.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1810.weights by decide +kernel]
        exact R1810.endpoints_ok) (sorted_of_strict _ R1810.strict)

theorem row1811 : RowHistogram (V2K14MovingAffine14.part2[3]) := by
  let r := V2K14MovingAffine14.part2[3]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1811.groups R1811.strict
  · rw [show r.sourceIndex = 1855 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1811.tape R1811.word (explicit_masks _) R1811.groups
      R1811.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1811.weights by decide +kernel]
        exact R1811.endpoints_ok) (sorted_of_strict _ R1811.strict)

theorem row1812 : RowHistogram (V2K14MovingAffine14.part2[4]) := by
  let r := V2K14MovingAffine14.part2[4]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1812.groups R1812.strict
  · rw [show r.sourceIndex = 1856 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1812.tape R1812.word (explicit_masks _) R1812.groups
      R1812.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1812.weights by decide +kernel]
        exact R1812.endpoints_ok) (sorted_of_strict _ R1812.strict)

theorem row1813 : RowHistogram (V2K14MovingAffine14.part2[5]) := by
  let r := V2K14MovingAffine14.part2[5]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1813.groups R1813.strict
  · rw [show r.sourceIndex = 1857 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1813.tape R1813.word (explicit_masks _) R1813.groups
      R1813.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1813.weights by decide +kernel]
        exact R1813.endpoints_ok) (sorted_of_strict _ R1813.strict)

theorem row1814 : RowHistogram (V2K14MovingAffine14.part2[6]) := by
  let r := V2K14MovingAffine14.part2[6]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1814.groups R1814.strict
  · rw [show r.sourceIndex = 1858 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1814.tape R1814.word (explicit_masks _) R1814.groups
      R1814.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1814.weights by decide +kernel]
        exact R1814.endpoints_ok) (sorted_of_strict _ R1814.strict)

theorem row1815 : RowHistogram (V2K14MovingAffine14.part2[7]) := by
  let r := V2K14MovingAffine14.part2[7]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1815.groups R1815.strict
  · rw [show r.sourceIndex = 1859 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1815.tape R1815.word (explicit_masks _) R1815.groups
      R1815.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1815.weights by decide +kernel]
        exact R1815.endpoints_ok) (sorted_of_strict _ R1815.strict)

theorem V2K14GroupRows226_covered : ∀ r ∈ V2K14MovingAffine14.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1808
  · exact row1809
  · exact row1810
  · exact row1811
  · exact row1812
  · exact row1813
  · exact row1814
  · exact row1815

end DistinctCycleLengths.V2K14Moving.GroupChecks
