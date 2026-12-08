module
public import DistinctCycleLengths.V2K14MovingAffine14
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1800
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence1801
public import DistinctCycleLengths.V2K14GroupEvidence1802
public import DistinctCycleLengths.V2K14GroupEvidence1803
public import DistinctCycleLengths.V2K14GroupEvidence1804
public import DistinctCycleLengths.V2K14GroupEvidence1805
public import DistinctCycleLengths.V2K14GroupEvidence1806
public import DistinctCycleLengths.V2K14GroupEvidence1807

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1800 : RowHistogram (V2K14MovingAffine14.part1[0]) := by
  let r := V2K14MovingAffine14.part1[0]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1800.groups R1800.strict
  · rw [show r.sourceIndex = 1844 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1800.tape R1800.word (explicit_masks _) R1800.groups
      R1800.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1800.weights by decide +kernel]
        exact R1800.endpoints_ok) (sorted_of_strict _ R1800.strict)

theorem row1801 : RowHistogram (V2K14MovingAffine14.part1[1]) := by
  let r := V2K14MovingAffine14.part1[1]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1801.groups R1801.strict
  · rw [show r.sourceIndex = 1845 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1801.tape R1801.word (explicit_masks _) R1801.groups
      R1801.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1801.weights by decide +kernel]
        exact R1801.endpoints_ok) (sorted_of_strict _ R1801.strict)

theorem row1802 : RowHistogram (V2K14MovingAffine14.part1[2]) := by
  let r := V2K14MovingAffine14.part1[2]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1802.groups R1802.strict
  · rw [show r.sourceIndex = 1846 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1802.tape R1802.word (explicit_masks _) R1802.groups
      R1802.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1802.weights by decide +kernel]
        exact R1802.endpoints_ok) (sorted_of_strict _ R1802.strict)

theorem row1803 : RowHistogram (V2K14MovingAffine14.part1[3]) := by
  let r := V2K14MovingAffine14.part1[3]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1803.groups R1803.strict
  · rw [show r.sourceIndex = 1847 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1803.tape R1803.word (explicit_masks _) R1803.groups
      R1803.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1803.weights by decide +kernel]
        exact R1803.endpoints_ok) (sorted_of_strict _ R1803.strict)

theorem row1804 : RowHistogram (V2K14MovingAffine14.part1[4]) := by
  let r := V2K14MovingAffine14.part1[4]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1804.groups R1804.strict
  · rw [show r.sourceIndex = 1848 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1804.tape R1804.word (explicit_masks _) R1804.groups
      R1804.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1804.weights by decide +kernel]
        exact R1804.endpoints_ok) (sorted_of_strict _ R1804.strict)

theorem row1805 : RowHistogram (V2K14MovingAffine14.part1[5]) := by
  let r := V2K14MovingAffine14.part1[5]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1805.groups R1805.strict
  · rw [show r.sourceIndex = 1849 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1805.tape R1805.word (explicit_masks _) R1805.groups
      R1805.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1805.weights by decide +kernel]
        exact R1805.endpoints_ok) (sorted_of_strict _ R1805.strict)

theorem row1806 : RowHistogram (V2K14MovingAffine14.part1[6]) := by
  let r := V2K14MovingAffine14.part1[6]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1806.groups R1806.strict
  · rw [show r.sourceIndex = 1850 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1806.tape R1806.word (explicit_masks _) R1806.groups
      R1806.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1806.weights by decide +kernel]
        exact R1806.endpoints_ok) (sorted_of_strict _ R1806.strict)

theorem row1807 : RowHistogram (V2K14MovingAffine14.part1[7]) := by
  let r := V2K14MovingAffine14.part1[7]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1807.groups R1807.strict
  · rw [show r.sourceIndex = 1851 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1807.tape R1807.word (explicit_masks _) R1807.groups
      R1807.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1807.weights by decide +kernel]
        exact R1807.endpoints_ok) (sorted_of_strict _ R1807.strict)

theorem V2K14GroupRows225_covered : ∀ r ∈ V2K14MovingAffine14.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1800
  · exact row1801
  · exact row1802
  · exact row1803
  · exact row1804
  · exact row1805
  · exact row1806
  · exact row1807

end DistinctCycleLengths.V2K14Moving.GroupChecks
