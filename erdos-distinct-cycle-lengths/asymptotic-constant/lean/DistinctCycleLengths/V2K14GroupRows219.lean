module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1752
public import DistinctCycleLengths.V2K14LargeTape282
public import DistinctCycleLengths.V2K14GroupEvidence1753
public import DistinctCycleLengths.V2K14LargeTape277
public import DistinctCycleLengths.V2K14GroupEvidence1754
public import DistinctCycleLengths.V2K14GroupEvidence1755
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14GroupEvidence1756
public import DistinctCycleLengths.V2K14GroupEvidence1757
public import DistinctCycleLengths.V2K14GroupEvidence1758
public import DistinctCycleLengths.V2K14MidShape010
public import DistinctCycleLengths.V2K14GroupEvidence1759
public import DistinctCycleLengths.V2K14MidShape057

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1752 : RowHistogram (V2K14MovingAffine13.part11[0]) := by
  let r := V2K14MovingAffine13.part11[0]
  let s := (LargeSpectra.data282.complete LargeSpectra.valid282 LargeSpectra.unique282)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1752.groups R1752.strict
  · rw [show r.sourceIndex = 1796 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1752.tape R1752.word (canonical_masks LargeSpectra.data282 LargeSpectra.valid282 LargeSpectra.unique282 LargeSpectra.Tape282.bits LargeSpectra.Tape282.valid) R1752.groups
      R1752.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1752.weights by decide +kernel]
        exact R1752.endpoints_ok) (sorted_of_strict _ R1752.strict)

theorem row1753 : RowHistogram (V2K14MovingAffine13.part11[1]) := by
  let r := V2K14MovingAffine13.part11[1]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1753.groups R1753.strict
  · rw [show r.sourceIndex = 1797 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1753.tape R1753.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R1753.groups
      R1753.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1753.weights by decide +kernel]
        exact R1753.endpoints_ok) (sorted_of_strict _ R1753.strict)

theorem row1754 : RowHistogram (V2K14MovingAffine13.part11[2]) := by
  let r := V2K14MovingAffine13.part11[2]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1754.groups R1754.strict
  · rw [show r.sourceIndex = 1798 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1754.tape R1754.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R1754.groups
      R1754.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1754.weights by decide +kernel]
        exact R1754.endpoints_ok) (sorted_of_strict _ R1754.strict)

theorem row1755 : RowHistogram (V2K14MovingAffine13.part11[3]) := by
  let r := V2K14MovingAffine13.part11[3]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1755.groups R1755.strict
  · rw [show r.sourceIndex = 1799 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1755.tape R1755.word (explicit_masks _) R1755.groups
      R1755.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1755.weights by decide +kernel]
        exact R1755.endpoints_ok) (sorted_of_strict _ R1755.strict)

theorem row1756 : RowHistogram (V2K14MovingAffine13.part11[4]) := by
  let r := V2K14MovingAffine13.part11[4]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1756.groups R1756.strict
  · rw [show r.sourceIndex = 1800 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1756.tape R1756.word (explicit_masks _) R1756.groups
      R1756.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1756.weights by decide +kernel]
        exact R1756.endpoints_ok) (sorted_of_strict _ R1756.strict)

theorem row1757 : RowHistogram (V2K14MovingAffine13.part11[5]) := by
  let r := V2K14MovingAffine13.part11[5]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1757.groups R1757.strict
  · rw [show r.sourceIndex = 1801 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R1757.tape R1757.word (explicit_masks _) R1757.groups
      R1757.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1757.weights by decide +kernel]
        exact R1757.endpoints_ok) (sorted_of_strict _ R1757.strict)

theorem row1758 : RowHistogram (V2K14MovingAffine13.part11[6]) := by
  let r := V2K14MovingAffine13.part11[6]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1758.groups R1758.strict
  · rw [show r.sourceIndex = 1802 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1758.tape R1758.word (explicit_masks _) R1758.groups
      R1758.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1758.weights by decide +kernel]
        exact R1758.endpoints_ok) (sorted_of_strict _ R1758.strict)

theorem row1759 : RowHistogram (V2K14MovingAffine13.part11[7]) := by
  let r := V2K14MovingAffine13.part11[7]
  let s := MidSpectra.shape57
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1759.groups R1759.strict
  · rw [show r.sourceIndex = 1803 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R1759.tape R1759.word (explicit_masks _) R1759.groups
      R1759.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1759.weights by decide +kernel]
        exact R1759.endpoints_ok) (sorted_of_strict _ R1759.strict)

theorem V2K14GroupRows219_covered : ∀ r ∈ V2K14MovingAffine13.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1752
  · exact row1753
  · exact row1754
  · exact row1755
  · exact row1756
  · exact row1757
  · exact row1758
  · exact row1759

end DistinctCycleLengths.V2K14Moving.GroupChecks
