module
public import DistinctCycleLengths.V2K14MovingAffine13
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1744
public import DistinctCycleLengths.V2K14MidShape092
public import DistinctCycleLengths.V2K14GroupEvidence1745
public import DistinctCycleLengths.V2K14MidShape048
public import DistinctCycleLengths.V2K14GroupEvidence1746
public import DistinctCycleLengths.V2K14MidShape105
public import DistinctCycleLengths.V2K14GroupEvidence1747
public import DistinctCycleLengths.V2K14LargeTape297
public import DistinctCycleLengths.V2K14GroupEvidence1748
public import DistinctCycleLengths.V2K14LargeTape238
public import DistinctCycleLengths.V2K14GroupEvidence1749
public import DistinctCycleLengths.V2K14MidShape008
public import DistinctCycleLengths.V2K14GroupEvidence1750
public import DistinctCycleLengths.V2K14MidShape006
public import DistinctCycleLengths.V2K14GroupEvidence1751
public import DistinctCycleLengths.V2K14MidShape135

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1744 : RowHistogram (V2K14MovingAffine13.part10[0]) := by
  let r := V2K14MovingAffine13.part10[0]
  let s := MidSpectra.shape92
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1744.groups R1744.strict
  · rw [show r.sourceIndex = 1788 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 172 R1744.tape R1744.word (explicit_masks _) R1744.groups
      R1744.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1744.weights by decide +kernel]
        exact R1744.endpoints_ok) (sorted_of_strict _ R1744.strict)

theorem row1745 : RowHistogram (V2K14MovingAffine13.part10[1]) := by
  let r := V2K14MovingAffine13.part10[1]
  let s := MidSpectra.shape48
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1745.groups R1745.strict
  · rw [show r.sourceIndex = 1789 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 199 R1745.tape R1745.word (explicit_masks _) R1745.groups
      R1745.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1745.weights by decide +kernel]
        exact R1745.endpoints_ok) (sorted_of_strict _ R1745.strict)

theorem row1746 : RowHistogram (V2K14MovingAffine13.part10[2]) := by
  let r := V2K14MovingAffine13.part10[2]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1746.groups R1746.strict
  · rw [show r.sourceIndex = 1790 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R1746.tape R1746.word (explicit_masks _) R1746.groups
      R1746.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1746.weights by decide +kernel]
        exact R1746.endpoints_ok) (sorted_of_strict _ R1746.strict)

theorem row1747 : RowHistogram (V2K14MovingAffine13.part10[3]) := by
  let r := V2K14MovingAffine13.part10[3]
  let s := (LargeSpectra.data297.complete LargeSpectra.valid297 LargeSpectra.unique297)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1747.groups R1747.strict
  · rw [show r.sourceIndex = 1791 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1747.tape R1747.word (canonical_masks LargeSpectra.data297 LargeSpectra.valid297 LargeSpectra.unique297 LargeSpectra.Tape297.bits LargeSpectra.Tape297.valid) R1747.groups
      R1747.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1747.weights by decide +kernel]
        exact R1747.endpoints_ok) (sorted_of_strict _ R1747.strict)

theorem row1748 : RowHistogram (V2K14MovingAffine13.part10[4]) := by
  let r := V2K14MovingAffine13.part10[4]
  let s := (LargeSpectra.data238.complete LargeSpectra.valid238 LargeSpectra.unique238)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1748.groups R1748.strict
  · rw [show r.sourceIndex = 1792 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R1748.tape R1748.word (canonical_masks LargeSpectra.data238 LargeSpectra.valid238 LargeSpectra.unique238 LargeSpectra.Tape238.bits LargeSpectra.Tape238.valid) R1748.groups
      R1748.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1748.weights by decide +kernel]
        exact R1748.endpoints_ok) (sorted_of_strict _ R1748.strict)

theorem row1749 : RowHistogram (V2K14MovingAffine13.part10[5]) := by
  let r := V2K14MovingAffine13.part10[5]
  let s := MidSpectra.shape8
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1749.groups R1749.strict
  · rw [show r.sourceIndex = 1793 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1749.tape R1749.word (explicit_masks _) R1749.groups
      R1749.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1749.weights by decide +kernel]
        exact R1749.endpoints_ok) (sorted_of_strict _ R1749.strict)

theorem row1750 : RowHistogram (V2K14MovingAffine13.part10[6]) := by
  let r := V2K14MovingAffine13.part10[6]
  let s := MidSpectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1750.groups R1750.strict
  · rw [show r.sourceIndex = 1794 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R1750.tape R1750.word (explicit_masks _) R1750.groups
      R1750.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1750.weights by decide +kernel]
        exact R1750.endpoints_ok) (sorted_of_strict _ R1750.strict)

theorem row1751 : RowHistogram (V2K14MovingAffine13.part10[7]) := by
  let r := V2K14MovingAffine13.part10[7]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1751.groups R1751.strict
  · rw [show r.sourceIndex = 1795 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R1751.tape R1751.word (explicit_masks _) R1751.groups
      R1751.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1751.weights by decide +kernel]
        exact R1751.endpoints_ok) (sorted_of_strict _ R1751.strict)

theorem V2K14GroupRows218_covered : ∀ r ∈ V2K14MovingAffine13.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1744
  · exact row1745
  · exact row1746
  · exact row1747
  · exact row1748
  · exact row1749
  · exact row1750
  · exact row1751

end DistinctCycleLengths.V2K14Moving.GroupChecks
