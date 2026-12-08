module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1688
public import DistinctCycleLengths.V2K14LargeTape277
public import DistinctCycleLengths.V2K14GroupEvidence1689
public import DistinctCycleLengths.V2K14MidShape010
public import DistinctCycleLengths.V2K14GroupEvidence1690
public import DistinctCycleLengths.V2K14LargeTape028
public import DistinctCycleLengths.V2K14GroupEvidence1691
public import DistinctCycleLengths.V2K14GroupEvidence1692
public import DistinctCycleLengths.V2K14GroupEvidence1693
public import DistinctCycleLengths.V2K14GroupEvidence1694
public import DistinctCycleLengths.V2K14GroupEvidence1695

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1688 : RowHistogram (V2K14MovingAffine13.part3[0]) := by
  let r := V2K14MovingAffine13.part3[0]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1688.groups R1688.strict
  · rw [show r.sourceIndex = 1732 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1688.tape R1688.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R1688.groups
      R1688.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1688.weights by decide +kernel]
        exact R1688.endpoints_ok) (sorted_of_strict _ R1688.strict)

theorem row1689 : RowHistogram (V2K14MovingAffine13.part3[1]) := by
  let r := V2K14MovingAffine13.part3[1]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1689.groups R1689.strict
  · rw [show r.sourceIndex = 1733 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1689.tape R1689.word (explicit_masks _) R1689.groups
      R1689.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1689.weights by decide +kernel]
        exact R1689.endpoints_ok) (sorted_of_strict _ R1689.strict)

theorem row1690 : RowHistogram (V2K14MovingAffine13.part3[2]) := by
  let r := V2K14MovingAffine13.part3[2]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1690.groups R1690.strict
  · rw [show r.sourceIndex = 1734 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1690.tape R1690.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R1690.groups
      R1690.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1690.weights by decide +kernel]
        exact R1690.endpoints_ok) (sorted_of_strict _ R1690.strict)

theorem row1691 : RowHistogram (V2K14MovingAffine13.part3[3]) := by
  let r := V2K14MovingAffine13.part3[3]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1691.groups R1691.strict
  · rw [show r.sourceIndex = 1735 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1691.tape R1691.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R1691.groups
      R1691.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1691.weights by decide +kernel]
        exact R1691.endpoints_ok) (sorted_of_strict _ R1691.strict)

theorem row1692 : RowHistogram (V2K14MovingAffine13.part3[4]) := by
  let r := V2K14MovingAffine13.part3[4]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1692.groups R1692.strict
  · rw [show r.sourceIndex = 1736 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1692.tape R1692.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R1692.groups
      R1692.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1692.weights by decide +kernel]
        exact R1692.endpoints_ok) (sorted_of_strict _ R1692.strict)

theorem row1693 : RowHistogram (V2K14MovingAffine13.part3[5]) := by
  let r := V2K14MovingAffine13.part3[5]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1693.groups R1693.strict
  · rw [show r.sourceIndex = 1737 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1693.tape R1693.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R1693.groups
      R1693.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1693.weights by decide +kernel]
        exact R1693.endpoints_ok) (sorted_of_strict _ R1693.strict)

theorem row1694 : RowHistogram (V2K14MovingAffine13.part3[6]) := by
  let r := V2K14MovingAffine13.part3[6]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1694.groups R1694.strict
  · rw [show r.sourceIndex = 1738 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1694.tape R1694.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R1694.groups
      R1694.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1694.weights by decide +kernel]
        exact R1694.endpoints_ok) (sorted_of_strict _ R1694.strict)

theorem row1695 : RowHistogram (V2K14MovingAffine13.part3[7]) := by
  let r := V2K14MovingAffine13.part3[7]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1695.groups R1695.strict
  · rw [show r.sourceIndex = 1739 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1695.tape R1695.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R1695.groups
      R1695.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1695.weights by decide +kernel]
        exact R1695.endpoints_ok) (sorted_of_strict _ R1695.strict)

theorem V2K14GroupRows211_covered : ∀ r ∈ V2K14MovingAffine13.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1688
  · exact row1689
  · exact row1690
  · exact row1691
  · exact row1692
  · exact row1693
  · exact row1694
  · exact row1695

end DistinctCycleLengths.V2K14Moving.GroupChecks
