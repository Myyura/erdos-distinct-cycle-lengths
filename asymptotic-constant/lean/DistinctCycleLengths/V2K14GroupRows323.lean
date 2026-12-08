module
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2584
public import DistinctCycleLengths.V2K14LargeTape289
public import DistinctCycleLengths.V2K14GroupEvidence2585
public import DistinctCycleLengths.V2K14LargeTape259
public import DistinctCycleLengths.V2K14GroupEvidence2586
public import DistinctCycleLengths.V2K14MidShape128
public import DistinctCycleLengths.V2K14GroupEvidence2587
public import DistinctCycleLengths.V2K14MidShape010
public import DistinctCycleLengths.V2K14GroupEvidence2588
public import DistinctCycleLengths.V2K14LargeTape049
public import DistinctCycleLengths.V2K14GroupEvidence2589
public import DistinctCycleLengths.V2K14GroupEvidence2590
public import DistinctCycleLengths.V2K14LargeTape272
public import DistinctCycleLengths.V2K14GroupEvidence2591
public import DistinctCycleLengths.V2K14LargeTape084

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2584 : RowHistogram (V2K14MovingAffine20.part3[0]) := by
  let r := V2K14MovingAffine20.part3[0]
  let s := (LargeSpectra.data289.complete LargeSpectra.valid289 LargeSpectra.unique289)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2584.groups R2584.strict
  · rw [show r.sourceIndex = 2628 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2584.tape R2584.word (canonical_masks LargeSpectra.data289 LargeSpectra.valid289 LargeSpectra.unique289 LargeSpectra.Tape289.bits LargeSpectra.Tape289.valid) R2584.groups
      R2584.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2584.weights by decide +kernel]
        exact R2584.endpoints_ok) (sorted_of_strict _ R2584.strict)

theorem row2585 : RowHistogram (V2K14MovingAffine20.part3[1]) := by
  let r := V2K14MovingAffine20.part3[1]
  let s := (LargeSpectra.data259.complete LargeSpectra.valid259 LargeSpectra.unique259)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2585.groups R2585.strict
  · rw [show r.sourceIndex = 2629 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2585.tape R2585.word (canonical_masks LargeSpectra.data259 LargeSpectra.valid259 LargeSpectra.unique259 LargeSpectra.Tape259.bits LargeSpectra.Tape259.valid) R2585.groups
      R2585.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2585.weights by decide +kernel]
        exact R2585.endpoints_ok) (sorted_of_strict _ R2585.strict)

theorem row2586 : RowHistogram (V2K14MovingAffine20.part3[2]) := by
  let r := V2K14MovingAffine20.part3[2]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2586.groups R2586.strict
  · rw [show r.sourceIndex = 2630 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2586.tape R2586.word (explicit_masks _) R2586.groups
      R2586.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2586.weights by decide +kernel]
        exact R2586.endpoints_ok) (sorted_of_strict _ R2586.strict)

theorem row2587 : RowHistogram (V2K14MovingAffine20.part3[3]) := by
  let r := V2K14MovingAffine20.part3[3]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2587.groups R2587.strict
  · rw [show r.sourceIndex = 2631 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2587.tape R2587.word (explicit_masks _) R2587.groups
      R2587.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2587.weights by decide +kernel]
        exact R2587.endpoints_ok) (sorted_of_strict _ R2587.strict)

theorem row2588 : RowHistogram (V2K14MovingAffine20.part3[4]) := by
  let r := V2K14MovingAffine20.part3[4]
  let s := (LargeSpectra.data49.complete LargeSpectra.valid49 LargeSpectra.unique49)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2588.groups R2588.strict
  · rw [show r.sourceIndex = 2632 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2588.tape R2588.word (canonical_masks LargeSpectra.data49 LargeSpectra.valid49 LargeSpectra.unique49 LargeSpectra.Tape049.bits LargeSpectra.Tape049.valid) R2588.groups
      R2588.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2588.weights by decide +kernel]
        exact R2588.endpoints_ok) (sorted_of_strict _ R2588.strict)

theorem row2589 : RowHistogram (V2K14MovingAffine20.part3[5]) := by
  let r := V2K14MovingAffine20.part3[5]
  let s := (LargeSpectra.data49.complete LargeSpectra.valid49 LargeSpectra.unique49)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2589.groups R2589.strict
  · rw [show r.sourceIndex = 2633 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2589.tape R2589.word (canonical_masks LargeSpectra.data49 LargeSpectra.valid49 LargeSpectra.unique49 LargeSpectra.Tape049.bits LargeSpectra.Tape049.valid) R2589.groups
      R2589.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2589.weights by decide +kernel]
        exact R2589.endpoints_ok) (sorted_of_strict _ R2589.strict)

theorem row2590 : RowHistogram (V2K14MovingAffine20.part3[6]) := by
  let r := V2K14MovingAffine20.part3[6]
  let s := (LargeSpectra.data272.complete LargeSpectra.valid272 LargeSpectra.unique272)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2590.groups R2590.strict
  · rw [show r.sourceIndex = 2634 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2590.tape R2590.word (canonical_masks LargeSpectra.data272 LargeSpectra.valid272 LargeSpectra.unique272 LargeSpectra.Tape272.bits LargeSpectra.Tape272.valid) R2590.groups
      R2590.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2590.weights by decide +kernel]
        exact R2590.endpoints_ok) (sorted_of_strict _ R2590.strict)

theorem row2591 : RowHistogram (V2K14MovingAffine20.part3[7]) := by
  let r := V2K14MovingAffine20.part3[7]
  let s := (LargeSpectra.data84.complete LargeSpectra.valid84 LargeSpectra.unique84)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2591.groups R2591.strict
  · rw [show r.sourceIndex = 2635 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2591.tape R2591.word (canonical_masks LargeSpectra.data84 LargeSpectra.valid84 LargeSpectra.unique84 LargeSpectra.Tape084.bits LargeSpectra.Tape084.valid) R2591.groups
      R2591.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2591.weights by decide +kernel]
        exact R2591.endpoints_ok) (sorted_of_strict _ R2591.strict)

theorem V2K14GroupRows323_covered : ∀ r ∈ V2K14MovingAffine20.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2584
  · exact row2585
  · exact row2586
  · exact row2587
  · exact row2588
  · exact row2589
  · exact row2590
  · exact row2591

end DistinctCycleLengths.V2K14Moving.GroupChecks
