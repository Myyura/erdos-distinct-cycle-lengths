module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1776
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence1777
public import DistinctCycleLengths.V2K14GroupEvidence1778
public import DistinctCycleLengths.V2K14GroupEvidence1779
public import DistinctCycleLengths.V2K14GroupEvidence1780
public import DistinctCycleLengths.V2K14GroupEvidence1781
public import DistinctCycleLengths.V2K14GroupEvidence1782
public import DistinctCycleLengths.V2K14GroupEvidence1783

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1776 : RowHistogram (V2K14MovingAffine13.part14[0]) := by
  let r := V2K14MovingAffine13.part14[0]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1776.groups R1776.strict
  · rw [show r.sourceIndex = 1820 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1776.tape R1776.word (explicit_masks _) R1776.groups
      R1776.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1776.weights by decide +kernel]
        exact R1776.endpoints_ok) (sorted_of_strict _ R1776.strict)

theorem row1777 : RowHistogram (V2K14MovingAffine13.part14[1]) := by
  let r := V2K14MovingAffine13.part14[1]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1777.groups R1777.strict
  · rw [show r.sourceIndex = 1821 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1777.tape R1777.word (explicit_masks _) R1777.groups
      R1777.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1777.weights by decide +kernel]
        exact R1777.endpoints_ok) (sorted_of_strict _ R1777.strict)

theorem row1778 : RowHistogram (V2K14MovingAffine13.part14[2]) := by
  let r := V2K14MovingAffine13.part14[2]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1778.groups R1778.strict
  · rw [show r.sourceIndex = 1822 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1778.tape R1778.word (explicit_masks _) R1778.groups
      R1778.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1778.weights by decide +kernel]
        exact R1778.endpoints_ok) (sorted_of_strict _ R1778.strict)

theorem row1779 : RowHistogram (V2K14MovingAffine13.part14[3]) := by
  let r := V2K14MovingAffine13.part14[3]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1779.groups R1779.strict
  · rw [show r.sourceIndex = 1823 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1779.tape R1779.word (explicit_masks _) R1779.groups
      R1779.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1779.weights by decide +kernel]
        exact R1779.endpoints_ok) (sorted_of_strict _ R1779.strict)

theorem row1780 : RowHistogram (V2K14MovingAffine13.part14[4]) := by
  let r := V2K14MovingAffine13.part14[4]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1780.groups R1780.strict
  · rw [show r.sourceIndex = 1824 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1780.tape R1780.word (explicit_masks _) R1780.groups
      R1780.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1780.weights by decide +kernel]
        exact R1780.endpoints_ok) (sorted_of_strict _ R1780.strict)

theorem row1781 : RowHistogram (V2K14MovingAffine13.part14[5]) := by
  let r := V2K14MovingAffine13.part14[5]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1781.groups R1781.strict
  · rw [show r.sourceIndex = 1825 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1781.tape R1781.word (explicit_masks _) R1781.groups
      R1781.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1781.weights by decide +kernel]
        exact R1781.endpoints_ok) (sorted_of_strict _ R1781.strict)

theorem row1782 : RowHistogram (V2K14MovingAffine13.part14[6]) := by
  let r := V2K14MovingAffine13.part14[6]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1782.groups R1782.strict
  · rw [show r.sourceIndex = 1826 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1782.tape R1782.word (explicit_masks _) R1782.groups
      R1782.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1782.weights by decide +kernel]
        exact R1782.endpoints_ok) (sorted_of_strict _ R1782.strict)

theorem row1783 : RowHistogram (V2K14MovingAffine13.part14[7]) := by
  let r := V2K14MovingAffine13.part14[7]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1783.groups R1783.strict
  · rw [show r.sourceIndex = 1827 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R1783.tape R1783.word (explicit_masks _) R1783.groups
      R1783.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1783.weights by decide +kernel]
        exact R1783.endpoints_ok) (sorted_of_strict _ R1783.strict)

theorem V2K14GroupRows222_covered : ∀ r ∈ V2K14MovingAffine13.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1776
  · exact row1777
  · exact row1778
  · exact row1779
  · exact row1780
  · exact row1781
  · exact row1782
  · exact row1783

end DistinctCycleLengths.V2K14Moving.GroupChecks
