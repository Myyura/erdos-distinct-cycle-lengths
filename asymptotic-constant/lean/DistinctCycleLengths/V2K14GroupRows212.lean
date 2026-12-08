module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1696
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14GroupEvidence1697
public import DistinctCycleLengths.V2K14GroupEvidence1698
public import DistinctCycleLengths.V2K14GroupEvidence1699
public import DistinctCycleLengths.V2K14GroupEvidence1700
public import DistinctCycleLengths.V2K14GroupEvidence1701
public import DistinctCycleLengths.V2K14MidShape010
public import DistinctCycleLengths.V2K14GroupEvidence1702
public import DistinctCycleLengths.V2K14LargeTape028
public import DistinctCycleLengths.V2K14GroupEvidence1703
public import DistinctCycleLengths.V2K14MidShape041

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1696 : RowHistogram (V2K14MovingAffine13.part4[0]) := by
  let r := V2K14MovingAffine13.part4[0]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1696.groups R1696.strict
  · rw [show r.sourceIndex = 1740 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1696.tape R1696.word (explicit_masks _) R1696.groups
      R1696.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1696.weights by decide +kernel]
        exact R1696.endpoints_ok) (sorted_of_strict _ R1696.strict)

theorem row1697 : RowHistogram (V2K14MovingAffine13.part4[1]) := by
  let r := V2K14MovingAffine13.part4[1]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1697.groups R1697.strict
  · rw [show r.sourceIndex = 1741 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1697.tape R1697.word (explicit_masks _) R1697.groups
      R1697.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1697.weights by decide +kernel]
        exact R1697.endpoints_ok) (sorted_of_strict _ R1697.strict)

theorem row1698 : RowHistogram (V2K14MovingAffine13.part4[2]) := by
  let r := V2K14MovingAffine13.part4[2]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1698.groups R1698.strict
  · rw [show r.sourceIndex = 1742 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1698.tape R1698.word (explicit_masks _) R1698.groups
      R1698.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1698.weights by decide +kernel]
        exact R1698.endpoints_ok) (sorted_of_strict _ R1698.strict)

theorem row1699 : RowHistogram (V2K14MovingAffine13.part4[3]) := by
  let r := V2K14MovingAffine13.part4[3]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1699.groups R1699.strict
  · rw [show r.sourceIndex = 1743 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1699.tape R1699.word (explicit_masks _) R1699.groups
      R1699.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1699.weights by decide +kernel]
        exact R1699.endpoints_ok) (sorted_of_strict _ R1699.strict)

theorem row1700 : RowHistogram (V2K14MovingAffine13.part4[4]) := by
  let r := V2K14MovingAffine13.part4[4]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1700.groups R1700.strict
  · rw [show r.sourceIndex = 1744 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1700.tape R1700.word (explicit_masks _) R1700.groups
      R1700.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1700.weights by decide +kernel]
        exact R1700.endpoints_ok) (sorted_of_strict _ R1700.strict)

theorem row1701 : RowHistogram (V2K14MovingAffine13.part4[5]) := by
  let r := V2K14MovingAffine13.part4[5]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1701.groups R1701.strict
  · rw [show r.sourceIndex = 1745 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1701.tape R1701.word (explicit_masks _) R1701.groups
      R1701.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1701.weights by decide +kernel]
        exact R1701.endpoints_ok) (sorted_of_strict _ R1701.strict)

theorem row1702 : RowHistogram (V2K14MovingAffine13.part4[6]) := by
  let r := V2K14MovingAffine13.part4[6]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1702.groups R1702.strict
  · rw [show r.sourceIndex = 1746 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1702.tape R1702.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R1702.groups
      R1702.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1702.weights by decide +kernel]
        exact R1702.endpoints_ok) (sorted_of_strict _ R1702.strict)

theorem row1703 : RowHistogram (V2K14MovingAffine13.part4[7]) := by
  let r := V2K14MovingAffine13.part4[7]
  let s := MidSpectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1703.groups R1703.strict
  · rw [show r.sourceIndex = 1747 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R1703.tape R1703.word (explicit_masks _) R1703.groups
      R1703.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1703.weights by decide +kernel]
        exact R1703.endpoints_ok) (sorted_of_strict _ R1703.strict)

theorem V2K14GroupRows212_covered : ∀ r ∈ V2K14MovingAffine13.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1696
  · exact row1697
  · exact row1698
  · exact row1699
  · exact row1700
  · exact row1701
  · exact row1702
  · exact row1703

end DistinctCycleLengths.V2K14Moving.GroupChecks
