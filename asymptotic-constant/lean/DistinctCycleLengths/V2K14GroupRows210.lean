module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1680
public import DistinctCycleLengths.V2K14MidShape010
public import DistinctCycleLengths.V2K14GroupEvidence1681
public import DistinctCycleLengths.V2K14GroupEvidence1682
public import DistinctCycleLengths.V2K14GroupEvidence1683
public import DistinctCycleLengths.V2K14LargeTape277
public import DistinctCycleLengths.V2K14GroupEvidence1684
public import DistinctCycleLengths.V2K14GroupEvidence1685
public import DistinctCycleLengths.V2K14LargeTape278
public import DistinctCycleLengths.V2K14GroupEvidence1686
public import DistinctCycleLengths.V2K14GroupEvidence1687

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1680 : RowHistogram (V2K14MovingAffine13.part2[0]) := by
  let r := V2K14MovingAffine13.part2[0]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1680.groups R1680.strict
  · rw [show r.sourceIndex = 1724 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1680.tape R1680.word (explicit_masks _) R1680.groups
      R1680.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1680.weights by decide +kernel]
        exact R1680.endpoints_ok) (sorted_of_strict _ R1680.strict)

theorem row1681 : RowHistogram (V2K14MovingAffine13.part2[1]) := by
  let r := V2K14MovingAffine13.part2[1]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1681.groups R1681.strict
  · rw [show r.sourceIndex = 1725 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1681.tape R1681.word (explicit_masks _) R1681.groups
      R1681.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1681.weights by decide +kernel]
        exact R1681.endpoints_ok) (sorted_of_strict _ R1681.strict)

theorem row1682 : RowHistogram (V2K14MovingAffine13.part2[2]) := by
  let r := V2K14MovingAffine13.part2[2]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1682.groups R1682.strict
  · rw [show r.sourceIndex = 1726 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1682.tape R1682.word (explicit_masks _) R1682.groups
      R1682.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1682.weights by decide +kernel]
        exact R1682.endpoints_ok) (sorted_of_strict _ R1682.strict)

theorem row1683 : RowHistogram (V2K14MovingAffine13.part2[3]) := by
  let r := V2K14MovingAffine13.part2[3]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1683.groups R1683.strict
  · rw [show r.sourceIndex = 1727 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1683.tape R1683.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R1683.groups
      R1683.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1683.weights by decide +kernel]
        exact R1683.endpoints_ok) (sorted_of_strict _ R1683.strict)

theorem row1684 : RowHistogram (V2K14MovingAffine13.part2[4]) := by
  let r := V2K14MovingAffine13.part2[4]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1684.groups R1684.strict
  · rw [show r.sourceIndex = 1728 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1684.tape R1684.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R1684.groups
      R1684.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1684.weights by decide +kernel]
        exact R1684.endpoints_ok) (sorted_of_strict _ R1684.strict)

theorem row1685 : RowHistogram (V2K14MovingAffine13.part2[5]) := by
  let r := V2K14MovingAffine13.part2[5]
  let s := (LargeSpectra.data278.complete LargeSpectra.valid278 LargeSpectra.unique278)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1685.groups R1685.strict
  · rw [show r.sourceIndex = 1729 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1685.tape R1685.word (canonical_masks LargeSpectra.data278 LargeSpectra.valid278 LargeSpectra.unique278 LargeSpectra.Tape278.bits LargeSpectra.Tape278.valid) R1685.groups
      R1685.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1685.weights by decide +kernel]
        exact R1685.endpoints_ok) (sorted_of_strict _ R1685.strict)

theorem row1686 : RowHistogram (V2K14MovingAffine13.part2[6]) := by
  let r := V2K14MovingAffine13.part2[6]
  let s := (LargeSpectra.data278.complete LargeSpectra.valid278 LargeSpectra.unique278)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1686.groups R1686.strict
  · rw [show r.sourceIndex = 1730 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1686.tape R1686.word (canonical_masks LargeSpectra.data278 LargeSpectra.valid278 LargeSpectra.unique278 LargeSpectra.Tape278.bits LargeSpectra.Tape278.valid) R1686.groups
      R1686.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1686.weights by decide +kernel]
        exact R1686.endpoints_ok) (sorted_of_strict _ R1686.strict)

theorem row1687 : RowHistogram (V2K14MovingAffine13.part2[7]) := by
  let r := V2K14MovingAffine13.part2[7]
  let s := (LargeSpectra.data278.complete LargeSpectra.valid278 LargeSpectra.unique278)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1687.groups R1687.strict
  · rw [show r.sourceIndex = 1731 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1687.tape R1687.word (canonical_masks LargeSpectra.data278 LargeSpectra.valid278 LargeSpectra.unique278 LargeSpectra.Tape278.bits LargeSpectra.Tape278.valid) R1687.groups
      R1687.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1687.weights by decide +kernel]
        exact R1687.endpoints_ok) (sorted_of_strict _ R1687.strict)

theorem V2K14GroupRows210_covered : ∀ r ∈ V2K14MovingAffine13.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1680
  · exact row1681
  · exact row1682
  · exact row1683
  · exact row1684
  · exact row1685
  · exact row1686
  · exact row1687

end DistinctCycleLengths.V2K14Moving.GroupChecks
