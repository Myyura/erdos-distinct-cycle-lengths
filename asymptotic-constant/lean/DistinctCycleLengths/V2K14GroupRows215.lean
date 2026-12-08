module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1720
public import DistinctCycleLengths.V2K14LargeTape213
public import DistinctCycleLengths.V2K14GroupEvidence1721
public import DistinctCycleLengths.V2K14LargeTape066
public import DistinctCycleLengths.V2K14GroupEvidence1722
public import DistinctCycleLengths.V2K14LargeTape328
public import DistinctCycleLengths.V2K14GroupEvidence1723
public import DistinctCycleLengths.V2K14GroupEvidence1724
public import DistinctCycleLengths.V2K14LargeTape320
public import DistinctCycleLengths.V2K14GroupEvidence1725
public import DistinctCycleLengths.V2K14LargeTape004
public import DistinctCycleLengths.V2K14GroupEvidence1726
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence1727
public import DistinctCycleLengths.V2K14MidShape110

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1720 : RowHistogram (V2K14MovingAffine13.part7[0]) := by
  let r := V2K14MovingAffine13.part7[0]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1720.groups R1720.strict
  · rw [show r.sourceIndex = 1764 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R1720.tape R1720.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R1720.groups
      R1720.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1720.weights by decide +kernel]
        exact R1720.endpoints_ok) (sorted_of_strict _ R1720.strict)

theorem row1721 : RowHistogram (V2K14MovingAffine13.part7[1]) := by
  let r := V2K14MovingAffine13.part7[1]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1721.groups R1721.strict
  · rw [show r.sourceIndex = 1765 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1721.tape R1721.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R1721.groups
      R1721.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1721.weights by decide +kernel]
        exact R1721.endpoints_ok) (sorted_of_strict _ R1721.strict)

theorem row1722 : RowHistogram (V2K14MovingAffine13.part7[2]) := by
  let r := V2K14MovingAffine13.part7[2]
  let s := (LargeSpectra.data328.complete LargeSpectra.valid328 LargeSpectra.unique328)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1722.groups R1722.strict
  · rw [show r.sourceIndex = 1766 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1722.tape R1722.word (canonical_masks LargeSpectra.data328 LargeSpectra.valid328 LargeSpectra.unique328 LargeSpectra.Tape328.bits LargeSpectra.Tape328.valid) R1722.groups
      R1722.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1722.weights by decide +kernel]
        exact R1722.endpoints_ok) (sorted_of_strict _ R1722.strict)

theorem row1723 : RowHistogram (V2K14MovingAffine13.part7[3]) := by
  let r := V2K14MovingAffine13.part7[3]
  let s := (LargeSpectra.data328.complete LargeSpectra.valid328 LargeSpectra.unique328)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1723.groups R1723.strict
  · rw [show r.sourceIndex = 1767 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1723.tape R1723.word (canonical_masks LargeSpectra.data328 LargeSpectra.valid328 LargeSpectra.unique328 LargeSpectra.Tape328.bits LargeSpectra.Tape328.valid) R1723.groups
      R1723.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1723.weights by decide +kernel]
        exact R1723.endpoints_ok) (sorted_of_strict _ R1723.strict)

theorem row1724 : RowHistogram (V2K14MovingAffine13.part7[4]) := by
  let r := V2K14MovingAffine13.part7[4]
  let s := (LargeSpectra.data320.complete LargeSpectra.valid320 LargeSpectra.unique320)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1724.groups R1724.strict
  · rw [show r.sourceIndex = 1768 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1724.tape R1724.word (canonical_masks LargeSpectra.data320 LargeSpectra.valid320 LargeSpectra.unique320 LargeSpectra.Tape320.bits LargeSpectra.Tape320.valid) R1724.groups
      R1724.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1724.weights by decide +kernel]
        exact R1724.endpoints_ok) (sorted_of_strict _ R1724.strict)

theorem row1725 : RowHistogram (V2K14MovingAffine13.part7[5]) := by
  let r := V2K14MovingAffine13.part7[5]
  let s := (LargeSpectra.data4.complete LargeSpectra.valid4 LargeSpectra.unique4)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1725.groups R1725.strict
  · rw [show r.sourceIndex = 1769 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1725.tape R1725.word (canonical_masks LargeSpectra.data4 LargeSpectra.valid4 LargeSpectra.unique4 LargeSpectra.Tape004.bits LargeSpectra.Tape004.valid) R1725.groups
      R1725.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1725.weights by decide +kernel]
        exact R1725.endpoints_ok) (sorted_of_strict _ R1725.strict)

theorem row1726 : RowHistogram (V2K14MovingAffine13.part7[6]) := by
  let r := V2K14MovingAffine13.part7[6]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1726.groups R1726.strict
  · rw [show r.sourceIndex = 1770 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1726.tape R1726.word (explicit_masks _) R1726.groups
      R1726.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1726.weights by decide +kernel]
        exact R1726.endpoints_ok) (sorted_of_strict _ R1726.strict)

theorem row1727 : RowHistogram (V2K14MovingAffine13.part7[7]) := by
  let r := V2K14MovingAffine13.part7[7]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1727.groups R1727.strict
  · rw [show r.sourceIndex = 1771 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R1727.tape R1727.word (explicit_masks _) R1727.groups
      R1727.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1727.weights by decide +kernel]
        exact R1727.endpoints_ok) (sorted_of_strict _ R1727.strict)

theorem V2K14GroupRows215_covered : ∀ r ∈ V2K14MovingAffine13.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1720
  · exact row1721
  · exact row1722
  · exact row1723
  · exact row1724
  · exact row1725
  · exact row1726
  · exact row1727

end DistinctCycleLengths.V2K14Moving.GroupChecks
