module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2744
public import DistinctCycleLengths.V2K14LargeTape164
public import DistinctCycleLengths.V2K14GroupEvidence2745
public import DistinctCycleLengths.V2K14LargeTape041
public import DistinctCycleLengths.V2K14GroupEvidence2746
public import DistinctCycleLengths.V2K14LargeTape075
public import DistinctCycleLengths.V2K14GroupEvidence2747
public import DistinctCycleLengths.V2K14MidShape133
public import DistinctCycleLengths.V2K14GroupEvidence2748
public import DistinctCycleLengths.V2K14LargeTape192
public import DistinctCycleLengths.V2K14GroupEvidence2749
public import DistinctCycleLengths.V2K14MidShape126
public import DistinctCycleLengths.V2K14GroupEvidence2750
public import DistinctCycleLengths.V2K14LargeTape191
public import DistinctCycleLengths.V2K14GroupEvidence2751
public import DistinctCycleLengths.V2K14LargeTape379

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2744 : RowHistogram (V2K14MovingAffine21.part7[0]) := by
  let r := V2K14MovingAffine21.part7[0]
  let s := (LargeSpectra.data164.complete LargeSpectra.valid164 LargeSpectra.unique164)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2744.groups R2744.strict
  · rw [show r.sourceIndex = 2788 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2744.tape R2744.word (canonical_masks LargeSpectra.data164 LargeSpectra.valid164 LargeSpectra.unique164 LargeSpectra.Tape164.bits LargeSpectra.Tape164.valid) R2744.groups
      R2744.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2744.weights by decide +kernel]
        exact R2744.endpoints_ok) (sorted_of_strict _ R2744.strict)

theorem row2745 : RowHistogram (V2K14MovingAffine21.part7[1]) := by
  let r := V2K14MovingAffine21.part7[1]
  let s := (LargeSpectra.data41.complete LargeSpectra.valid41 LargeSpectra.unique41)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2745.groups R2745.strict
  · rw [show r.sourceIndex = 2789 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2745.tape R2745.word (canonical_masks LargeSpectra.data41 LargeSpectra.valid41 LargeSpectra.unique41 LargeSpectra.Tape041.bits LargeSpectra.Tape041.valid) R2745.groups
      R2745.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2745.weights by decide +kernel]
        exact R2745.endpoints_ok) (sorted_of_strict _ R2745.strict)

theorem row2746 : RowHistogram (V2K14MovingAffine21.part7[2]) := by
  let r := V2K14MovingAffine21.part7[2]
  let s := (LargeSpectra.data75.complete LargeSpectra.valid75 LargeSpectra.unique75)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2746.groups R2746.strict
  · rw [show r.sourceIndex = 2790 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2746.tape R2746.word (canonical_masks LargeSpectra.data75 LargeSpectra.valid75 LargeSpectra.unique75 LargeSpectra.Tape075.bits LargeSpectra.Tape075.valid) R2746.groups
      R2746.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2746.weights by decide +kernel]
        exact R2746.endpoints_ok) (sorted_of_strict _ R2746.strict)

theorem row2747 : RowHistogram (V2K14MovingAffine21.part7[3]) := by
  let r := V2K14MovingAffine21.part7[3]
  let s := MidSpectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2747.groups R2747.strict
  · rw [show r.sourceIndex = 2791 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2747.tape R2747.word (explicit_masks _) R2747.groups
      R2747.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2747.weights by decide +kernel]
        exact R2747.endpoints_ok) (sorted_of_strict _ R2747.strict)

theorem row2748 : RowHistogram (V2K14MovingAffine21.part7[4]) := by
  let r := V2K14MovingAffine21.part7[4]
  let s := (LargeSpectra.data192.complete LargeSpectra.valid192 LargeSpectra.unique192)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2748.groups R2748.strict
  · rw [show r.sourceIndex = 2792 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2748.tape R2748.word (canonical_masks LargeSpectra.data192 LargeSpectra.valid192 LargeSpectra.unique192 LargeSpectra.Tape192.bits LargeSpectra.Tape192.valid) R2748.groups
      R2748.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2748.weights by decide +kernel]
        exact R2748.endpoints_ok) (sorted_of_strict _ R2748.strict)

theorem row2749 : RowHistogram (V2K14MovingAffine21.part7[5]) := by
  let r := V2K14MovingAffine21.part7[5]
  let s := MidSpectra.shape126
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2749.groups R2749.strict
  · rw [show r.sourceIndex = 2793 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2749.tape R2749.word (explicit_masks _) R2749.groups
      R2749.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2749.weights by decide +kernel]
        exact R2749.endpoints_ok) (sorted_of_strict _ R2749.strict)

theorem row2750 : RowHistogram (V2K14MovingAffine21.part7[6]) := by
  let r := V2K14MovingAffine21.part7[6]
  let s := (LargeSpectra.data191.complete LargeSpectra.valid191 LargeSpectra.unique191)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2750.groups R2750.strict
  · rw [show r.sourceIndex = 2794 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2750.tape R2750.word (canonical_masks LargeSpectra.data191 LargeSpectra.valid191 LargeSpectra.unique191 LargeSpectra.Tape191.bits LargeSpectra.Tape191.valid) R2750.groups
      R2750.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2750.weights by decide +kernel]
        exact R2750.endpoints_ok) (sorted_of_strict _ R2750.strict)

theorem row2751 : RowHistogram (V2K14MovingAffine21.part7[7]) := by
  let r := V2K14MovingAffine21.part7[7]
  let s := (LargeSpectra.data379.complete LargeSpectra.valid379 LargeSpectra.unique379)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2751.groups R2751.strict
  · rw [show r.sourceIndex = 2795 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 16384 R2751.tape R2751.word (canonical_masks LargeSpectra.data379 LargeSpectra.valid379 LargeSpectra.unique379 LargeSpectra.Tape379.bits LargeSpectra.Tape379.valid) R2751.groups
      R2751.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2751.weights by decide +kernel]
        exact R2751.endpoints_ok) (sorted_of_strict _ R2751.strict)

theorem V2K14GroupRows343_covered : ∀ r ∈ V2K14MovingAffine21.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2744
  · exact row2745
  · exact row2746
  · exact row2747
  · exact row2748
  · exact row2749
  · exact row2750
  · exact row2751

end DistinctCycleLengths.V2K14Moving.GroupChecks
