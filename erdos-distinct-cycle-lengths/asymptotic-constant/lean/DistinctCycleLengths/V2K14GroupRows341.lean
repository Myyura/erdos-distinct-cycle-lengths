module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2728
public import DistinctCycleLengths.V2K14MidShape114
public import DistinctCycleLengths.V2K14GroupEvidence2729
public import DistinctCycleLengths.V2K14LargeTape168
public import DistinctCycleLengths.V2K14GroupEvidence2730
public import DistinctCycleLengths.V2K14MidShape132
public import DistinctCycleLengths.V2K14GroupEvidence2731
public import DistinctCycleLengths.V2K14MidShape116
public import DistinctCycleLengths.V2K14GroupEvidence2732
public import DistinctCycleLengths.V2K14LargeTape175
public import DistinctCycleLengths.V2K14GroupEvidence2733
public import DistinctCycleLengths.V2K14MidShape080
public import DistinctCycleLengths.V2K14GroupEvidence2734
public import DistinctCycleLengths.V2K14LargeTape197
public import DistinctCycleLengths.V2K14GroupEvidence2735
public import DistinctCycleLengths.V2K14LargeTape076

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2728 : RowHistogram (V2K14MovingAffine21.part5[0]) := by
  let r := V2K14MovingAffine21.part5[0]
  let s := MidSpectra.shape114
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2728.groups R2728.strict
  · rw [show r.sourceIndex = 2772 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 187 R2728.tape R2728.word (explicit_masks _) R2728.groups
      R2728.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2728.weights by decide +kernel]
        exact R2728.endpoints_ok) (sorted_of_strict _ R2728.strict)

theorem row2729 : RowHistogram (V2K14MovingAffine21.part5[1]) := by
  let r := V2K14MovingAffine21.part5[1]
  let s := (LargeSpectra.data168.complete LargeSpectra.valid168 LargeSpectra.unique168)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2729.groups R2729.strict
  · rw [show r.sourceIndex = 2773 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2729.tape R2729.word (canonical_masks LargeSpectra.data168 LargeSpectra.valid168 LargeSpectra.unique168 LargeSpectra.Tape168.bits LargeSpectra.Tape168.valid) R2729.groups
      R2729.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2729.weights by decide +kernel]
        exact R2729.endpoints_ok) (sorted_of_strict _ R2729.strict)

theorem row2730 : RowHistogram (V2K14MovingAffine21.part5[2]) := by
  let r := V2K14MovingAffine21.part5[2]
  let s := MidSpectra.shape132
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2730.groups R2730.strict
  · rw [show r.sourceIndex = 2774 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2730.tape R2730.word (explicit_masks _) R2730.groups
      R2730.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2730.weights by decide +kernel]
        exact R2730.endpoints_ok) (sorted_of_strict _ R2730.strict)

theorem row2731 : RowHistogram (V2K14MovingAffine21.part5[3]) := by
  let r := V2K14MovingAffine21.part5[3]
  let s := MidSpectra.shape116
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2731.groups R2731.strict
  · rw [show r.sourceIndex = 2775 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2731.tape R2731.word (explicit_masks _) R2731.groups
      R2731.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2731.weights by decide +kernel]
        exact R2731.endpoints_ok) (sorted_of_strict _ R2731.strict)

theorem row2732 : RowHistogram (V2K14MovingAffine21.part5[4]) := by
  let r := V2K14MovingAffine21.part5[4]
  let s := (LargeSpectra.data175.complete LargeSpectra.valid175 LargeSpectra.unique175)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2732.groups R2732.strict
  · rw [show r.sourceIndex = 2776 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2732.tape R2732.word (canonical_masks LargeSpectra.data175 LargeSpectra.valid175 LargeSpectra.unique175 LargeSpectra.Tape175.bits LargeSpectra.Tape175.valid) R2732.groups
      R2732.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2732.weights by decide +kernel]
        exact R2732.endpoints_ok) (sorted_of_strict _ R2732.strict)

theorem row2733 : RowHistogram (V2K14MovingAffine21.part5[5]) := by
  let r := V2K14MovingAffine21.part5[5]
  let s := MidSpectra.shape80
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2733.groups R2733.strict
  · rw [show r.sourceIndex = 2777 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2733.tape R2733.word (explicit_masks _) R2733.groups
      R2733.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2733.weights by decide +kernel]
        exact R2733.endpoints_ok) (sorted_of_strict _ R2733.strict)

theorem row2734 : RowHistogram (V2K14MovingAffine21.part5[6]) := by
  let r := V2K14MovingAffine21.part5[6]
  let s := (LargeSpectra.data197.complete LargeSpectra.valid197 LargeSpectra.unique197)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2734.groups R2734.strict
  · rw [show r.sourceIndex = 2778 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2734.tape R2734.word (canonical_masks LargeSpectra.data197 LargeSpectra.valid197 LargeSpectra.unique197 LargeSpectra.Tape197.bits LargeSpectra.Tape197.valid) R2734.groups
      R2734.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2734.weights by decide +kernel]
        exact R2734.endpoints_ok) (sorted_of_strict _ R2734.strict)

theorem row2735 : RowHistogram (V2K14MovingAffine21.part5[7]) := by
  let r := V2K14MovingAffine21.part5[7]
  let s := (LargeSpectra.data76.complete LargeSpectra.valid76 LargeSpectra.unique76)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2735.groups R2735.strict
  · rw [show r.sourceIndex = 2779 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2735.tape R2735.word (canonical_masks LargeSpectra.data76 LargeSpectra.valid76 LargeSpectra.unique76 LargeSpectra.Tape076.bits LargeSpectra.Tape076.valid) R2735.groups
      R2735.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2735.weights by decide +kernel]
        exact R2735.endpoints_ok) (sorted_of_strict _ R2735.strict)

theorem V2K14GroupRows341_covered : ∀ r ∈ V2K14MovingAffine21.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2728
  · exact row2729
  · exact row2730
  · exact row2731
  · exact row2732
  · exact row2733
  · exact row2734
  · exact row2735

end DistinctCycleLengths.V2K14Moving.GroupChecks
