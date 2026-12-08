module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1736
public import DistinctCycleLengths.V2K14LargeTape277
public import DistinctCycleLengths.V2K14GroupEvidence1737
public import DistinctCycleLengths.V2K14LargeTape028
public import DistinctCycleLengths.V2K14GroupEvidence1738
public import DistinctCycleLengths.V2K14GroupEvidence1739
public import DistinctCycleLengths.V2K14MidShape024
public import DistinctCycleLengths.V2K14GroupEvidence1740
public import DistinctCycleLengths.V2K14LargeTape022
public import DistinctCycleLengths.V2K14GroupEvidence1741
public import DistinctCycleLengths.V2K14LargeTape124
public import DistinctCycleLengths.V2K14GroupEvidence1742
public import DistinctCycleLengths.V2K14LargeTape244
public import DistinctCycleLengths.V2K14GroupEvidence1743
public import DistinctCycleLengths.V2K14LargeTape195

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1736 : RowHistogram (V2K14MovingAffine13.part9[0]) := by
  let r := V2K14MovingAffine13.part9[0]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1736.groups R1736.strict
  · rw [show r.sourceIndex = 1780 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1736.tape R1736.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R1736.groups
      R1736.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1736.weights by decide +kernel]
        exact R1736.endpoints_ok) (sorted_of_strict _ R1736.strict)

theorem row1737 : RowHistogram (V2K14MovingAffine13.part9[1]) := by
  let r := V2K14MovingAffine13.part9[1]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1737.groups R1737.strict
  · rw [show r.sourceIndex = 1781 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1737.tape R1737.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R1737.groups
      R1737.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1737.weights by decide +kernel]
        exact R1737.endpoints_ok) (sorted_of_strict _ R1737.strict)

theorem row1738 : RowHistogram (V2K14MovingAffine13.part9[2]) := by
  let r := V2K14MovingAffine13.part9[2]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1738.groups R1738.strict
  · rw [show r.sourceIndex = 1782 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1738.tape R1738.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R1738.groups
      R1738.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1738.weights by decide +kernel]
        exact R1738.endpoints_ok) (sorted_of_strict _ R1738.strict)

theorem row1739 : RowHistogram (V2K14MovingAffine13.part9[3]) := by
  let r := V2K14MovingAffine13.part9[3]
  let s := MidSpectra.shape24
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1739.groups R1739.strict
  · rw [show r.sourceIndex = 1783 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 95 R1739.tape R1739.word (explicit_masks _) R1739.groups
      R1739.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1739.weights by decide +kernel]
        exact R1739.endpoints_ok) (sorted_of_strict _ R1739.strict)

theorem row1740 : RowHistogram (V2K14MovingAffine13.part9[4]) := by
  let r := V2K14MovingAffine13.part9[4]
  let s := (LargeSpectra.data22.complete LargeSpectra.valid22 LargeSpectra.unique22)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1740.groups R1740.strict
  · rw [show r.sourceIndex = 1784 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1740.tape R1740.word (canonical_masks LargeSpectra.data22 LargeSpectra.valid22 LargeSpectra.unique22 LargeSpectra.Tape022.bits LargeSpectra.Tape022.valid) R1740.groups
      R1740.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1740.weights by decide +kernel]
        exact R1740.endpoints_ok) (sorted_of_strict _ R1740.strict)

theorem row1741 : RowHistogram (V2K14MovingAffine13.part9[5]) := by
  let r := V2K14MovingAffine13.part9[5]
  let s := (LargeSpectra.data124.complete LargeSpectra.valid124 LargeSpectra.unique124)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1741.groups R1741.strict
  · rw [show r.sourceIndex = 1785 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R1741.tape R1741.word (canonical_masks LargeSpectra.data124 LargeSpectra.valid124 LargeSpectra.unique124 LargeSpectra.Tape124.bits LargeSpectra.Tape124.valid) R1741.groups
      R1741.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1741.weights by decide +kernel]
        exact R1741.endpoints_ok) (sorted_of_strict _ R1741.strict)

theorem row1742 : RowHistogram (V2K14MovingAffine13.part9[6]) := by
  let r := V2K14MovingAffine13.part9[6]
  let s := (LargeSpectra.data244.complete LargeSpectra.valid244 LargeSpectra.unique244)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1742.groups R1742.strict
  · rw [show r.sourceIndex = 1786 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1742.tape R1742.word (canonical_masks LargeSpectra.data244 LargeSpectra.valid244 LargeSpectra.unique244 LargeSpectra.Tape244.bits LargeSpectra.Tape244.valid) R1742.groups
      R1742.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1742.weights by decide +kernel]
        exact R1742.endpoints_ok) (sorted_of_strict _ R1742.strict)

theorem row1743 : RowHistogram (V2K14MovingAffine13.part9[7]) := by
  let r := V2K14MovingAffine13.part9[7]
  let s := (LargeSpectra.data195.complete LargeSpectra.valid195 LargeSpectra.unique195)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1743.groups R1743.strict
  · rw [show r.sourceIndex = 1787 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R1743.tape R1743.word (canonical_masks LargeSpectra.data195 LargeSpectra.valid195 LargeSpectra.unique195 LargeSpectra.Tape195.bits LargeSpectra.Tape195.valid) R1743.groups
      R1743.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1743.weights by decide +kernel]
        exact R1743.endpoints_ok) (sorted_of_strict _ R1743.strict)

theorem V2K14GroupRows217_covered : ∀ r ∈ V2K14MovingAffine13.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1736
  · exact row1737
  · exact row1738
  · exact row1739
  · exact row1740
  · exact row1741
  · exact row1742
  · exact row1743

end DistinctCycleLengths.V2K14Moving.GroupChecks
