module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1760
public import DistinctCycleLengths.V2K14MidShape057
public import DistinctCycleLengths.V2K14GroupEvidence1761
public import DistinctCycleLengths.V2K14GroupEvidence1762
public import DistinctCycleLengths.V2K14GroupEvidence1763
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14GroupEvidence1764
public import DistinctCycleLengths.V2K14GroupEvidence1765
public import DistinctCycleLengths.V2K14MidShape074
public import DistinctCycleLengths.V2K14GroupEvidence1766
public import DistinctCycleLengths.V2K14MidShape051
public import DistinctCycleLengths.V2K14GroupEvidence1767
public import DistinctCycleLengths.V2K14MidShape041

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1760 : RowHistogram (V2K14MovingAffine13.part12[0]) := by
  let r := V2K14MovingAffine13.part12[0]
  let s := MidSpectra.shape57
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1760.groups R1760.strict
  · rw [show r.sourceIndex = 1804 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R1760.tape R1760.word (explicit_masks _) R1760.groups
      R1760.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1760.weights by decide +kernel]
        exact R1760.endpoints_ok) (sorted_of_strict _ R1760.strict)

theorem row1761 : RowHistogram (V2K14MovingAffine13.part12[1]) := by
  let r := V2K14MovingAffine13.part12[1]
  let s := MidSpectra.shape57
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1761.groups R1761.strict
  · rw [show r.sourceIndex = 1805 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R1761.tape R1761.word (explicit_masks _) R1761.groups
      R1761.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1761.weights by decide +kernel]
        exact R1761.endpoints_ok) (sorted_of_strict _ R1761.strict)

theorem row1762 : RowHistogram (V2K14MovingAffine13.part12[2]) := by
  let r := V2K14MovingAffine13.part12[2]
  let s := MidSpectra.shape57
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1762.groups R1762.strict
  · rw [show r.sourceIndex = 1806 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R1762.tape R1762.word (explicit_masks _) R1762.groups
      R1762.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1762.weights by decide +kernel]
        exact R1762.endpoints_ok) (sorted_of_strict _ R1762.strict)

theorem row1763 : RowHistogram (V2K14MovingAffine13.part12[3]) := by
  let r := V2K14MovingAffine13.part12[3]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1763.groups R1763.strict
  · rw [show r.sourceIndex = 1807 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1763.tape R1763.word (explicit_masks _) R1763.groups
      R1763.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1763.weights by decide +kernel]
        exact R1763.endpoints_ok) (sorted_of_strict _ R1763.strict)

theorem row1764 : RowHistogram (V2K14MovingAffine13.part12[4]) := by
  let r := V2K14MovingAffine13.part12[4]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1764.groups R1764.strict
  · rw [show r.sourceIndex = 1808 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1764.tape R1764.word (explicit_masks _) R1764.groups
      R1764.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1764.weights by decide +kernel]
        exact R1764.endpoints_ok) (sorted_of_strict _ R1764.strict)

theorem row1765 : RowHistogram (V2K14MovingAffine13.part12[5]) := by
  let r := V2K14MovingAffine13.part12[5]
  let s := MidSpectra.shape74
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1765.groups R1765.strict
  · rw [show r.sourceIndex = 1809 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R1765.tape R1765.word (explicit_masks _) R1765.groups
      R1765.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1765.weights by decide +kernel]
        exact R1765.endpoints_ok) (sorted_of_strict _ R1765.strict)

theorem row1766 : RowHistogram (V2K14MovingAffine13.part12[6]) := by
  let r := V2K14MovingAffine13.part12[6]
  let s := MidSpectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1766.groups R1766.strict
  · rw [show r.sourceIndex = 1810 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R1766.tape R1766.word (explicit_masks _) R1766.groups
      R1766.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1766.weights by decide +kernel]
        exact R1766.endpoints_ok) (sorted_of_strict _ R1766.strict)

theorem row1767 : RowHistogram (V2K14MovingAffine13.part12[7]) := by
  let r := V2K14MovingAffine13.part12[7]
  let s := MidSpectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1767.groups R1767.strict
  · rw [show r.sourceIndex = 1811 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R1767.tape R1767.word (explicit_masks _) R1767.groups
      R1767.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1767.weights by decide +kernel]
        exact R1767.endpoints_ok) (sorted_of_strict _ R1767.strict)

theorem V2K14GroupRows220_covered : ∀ r ∈ V2K14MovingAffine13.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1760
  · exact row1761
  · exact row1762
  · exact row1763
  · exact row1764
  · exact row1765
  · exact row1766
  · exact row1767

end DistinctCycleLengths.V2K14Moving.GroupChecks
