module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2712
public import DistinctCycleLengths.V2K14MidShape134
public import DistinctCycleLengths.V2K14GroupEvidence2713
public import DistinctCycleLengths.V2K14LargeTape303
public import DistinctCycleLengths.V2K14GroupEvidence2714
public import DistinctCycleLengths.V2K14LargeTape078
public import DistinctCycleLengths.V2K14GroupEvidence2715
public import DistinctCycleLengths.V2K14LargeTape173
public import DistinctCycleLengths.V2K14GroupEvidence2716
public import DistinctCycleLengths.V2K14MidShape099
public import DistinctCycleLengths.V2K14GroupEvidence2717
public import DistinctCycleLengths.V2K14MidShape117
public import DistinctCycleLengths.V2K14GroupEvidence2718
public import DistinctCycleLengths.V2K14MidShape026
public import DistinctCycleLengths.V2K14GroupEvidence2719
public import DistinctCycleLengths.V2K14LargeTape071

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2712 : RowHistogram (V2K14MovingAffine21.part3[0]) := by
  let r := V2K14MovingAffine21.part3[0]
  let s := MidSpectra.shape134
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2712.groups R2712.strict
  · rw [show r.sourceIndex = 2756 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R2712.tape R2712.word (explicit_masks _) R2712.groups
      R2712.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2712.weights by decide +kernel]
        exact R2712.endpoints_ok) (sorted_of_strict _ R2712.strict)

theorem row2713 : RowHistogram (V2K14MovingAffine21.part3[1]) := by
  let r := V2K14MovingAffine21.part3[1]
  let s := (LargeSpectra.data303.complete LargeSpectra.valid303 LargeSpectra.unique303)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2713.groups R2713.strict
  · rw [show r.sourceIndex = 2757 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2713.tape R2713.word (canonical_masks LargeSpectra.data303 LargeSpectra.valid303 LargeSpectra.unique303 LargeSpectra.Tape303.bits LargeSpectra.Tape303.valid) R2713.groups
      R2713.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2713.weights by decide +kernel]
        exact R2713.endpoints_ok) (sorted_of_strict _ R2713.strict)

theorem row2714 : RowHistogram (V2K14MovingAffine21.part3[2]) := by
  let r := V2K14MovingAffine21.part3[2]
  let s := (LargeSpectra.data78.complete LargeSpectra.valid78 LargeSpectra.unique78)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2714.groups R2714.strict
  · rw [show r.sourceIndex = 2758 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2714.tape R2714.word (canonical_masks LargeSpectra.data78 LargeSpectra.valid78 LargeSpectra.unique78 LargeSpectra.Tape078.bits LargeSpectra.Tape078.valid) R2714.groups
      R2714.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2714.weights by decide +kernel]
        exact R2714.endpoints_ok) (sorted_of_strict _ R2714.strict)

theorem row2715 : RowHistogram (V2K14MovingAffine21.part3[3]) := by
  let r := V2K14MovingAffine21.part3[3]
  let s := (LargeSpectra.data173.complete LargeSpectra.valid173 LargeSpectra.unique173)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2715.groups R2715.strict
  · rw [show r.sourceIndex = 2759 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2715.tape R2715.word (canonical_masks LargeSpectra.data173 LargeSpectra.valid173 LargeSpectra.unique173 LargeSpectra.Tape173.bits LargeSpectra.Tape173.valid) R2715.groups
      R2715.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2715.weights by decide +kernel]
        exact R2715.endpoints_ok) (sorted_of_strict _ R2715.strict)

theorem row2716 : RowHistogram (V2K14MovingAffine21.part3[4]) := by
  let r := V2K14MovingAffine21.part3[4]
  let s := MidSpectra.shape99
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2716.groups R2716.strict
  · rw [show r.sourceIndex = 2760 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2716.tape R2716.word (explicit_masks _) R2716.groups
      R2716.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2716.weights by decide +kernel]
        exact R2716.endpoints_ok) (sorted_of_strict _ R2716.strict)

theorem row2717 : RowHistogram (V2K14MovingAffine21.part3[5]) := by
  let r := V2K14MovingAffine21.part3[5]
  let s := MidSpectra.shape117
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2717.groups R2717.strict
  · rw [show r.sourceIndex = 2761 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2717.tape R2717.word (explicit_masks _) R2717.groups
      R2717.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2717.weights by decide +kernel]
        exact R2717.endpoints_ok) (sorted_of_strict _ R2717.strict)

theorem row2718 : RowHistogram (V2K14MovingAffine21.part3[6]) := by
  let r := V2K14MovingAffine21.part3[6]
  let s := MidSpectra.shape26
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2718.groups R2718.strict
  · rw [show r.sourceIndex = 2762 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 94 R2718.tape R2718.word (explicit_masks _) R2718.groups
      R2718.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2718.weights by decide +kernel]
        exact R2718.endpoints_ok) (sorted_of_strict _ R2718.strict)

theorem row2719 : RowHistogram (V2K14MovingAffine21.part3[7]) := by
  let r := V2K14MovingAffine21.part3[7]
  let s := (LargeSpectra.data71.complete LargeSpectra.valid71 LargeSpectra.unique71)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2719.groups R2719.strict
  · rw [show r.sourceIndex = 2763 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2719.tape R2719.word (canonical_masks LargeSpectra.data71 LargeSpectra.valid71 LargeSpectra.unique71 LargeSpectra.Tape071.bits LargeSpectra.Tape071.valid) R2719.groups
      R2719.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2719.weights by decide +kernel]
        exact R2719.endpoints_ok) (sorted_of_strict _ R2719.strict)

theorem V2K14GroupRows339_covered : ∀ r ∈ V2K14MovingAffine21.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2712
  · exact row2713
  · exact row2714
  · exact row2715
  · exact row2716
  · exact row2717
  · exact row2718
  · exact row2719

end DistinctCycleLengths.V2K14Moving.GroupChecks
