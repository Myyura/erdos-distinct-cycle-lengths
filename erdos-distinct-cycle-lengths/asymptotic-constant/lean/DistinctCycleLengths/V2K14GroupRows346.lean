module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2768
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence2769
public import DistinctCycleLengths.V2K14LargeTape286
public import DistinctCycleLengths.V2K14GroupEvidence2770
public import DistinctCycleLengths.V2K14LargeTape213
public import DistinctCycleLengths.V2K14GroupEvidence2771
public import DistinctCycleLengths.V2K14LargeTape095
public import DistinctCycleLengths.V2K14GroupEvidence2772
public import DistinctCycleLengths.V2K14GroupEvidence2773
public import DistinctCycleLengths.V2K14LargeTape224
public import DistinctCycleLengths.V2K14GroupEvidence2774
public import DistinctCycleLengths.V2K14GroupEvidence2775
public import DistinctCycleLengths.V2K14LargeTape097

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2768 : RowHistogram (V2K14MovingAffine21.part10[0]) := by
  let r := V2K14MovingAffine21.part10[0]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2768.groups R2768.strict
  · rw [show r.sourceIndex = 2812 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2768.tape R2768.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2768.groups
      R2768.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2768.weights by decide +kernel]
        exact R2768.endpoints_ok) (sorted_of_strict _ R2768.strict)

theorem row2769 : RowHistogram (V2K14MovingAffine21.part10[1]) := by
  let r := V2K14MovingAffine21.part10[1]
  let s := (LargeSpectra.data286.complete LargeSpectra.valid286 LargeSpectra.unique286)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2769.groups R2769.strict
  · rw [show r.sourceIndex = 2813 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2769.tape R2769.word (canonical_masks LargeSpectra.data286 LargeSpectra.valid286 LargeSpectra.unique286 LargeSpectra.Tape286.bits LargeSpectra.Tape286.valid) R2769.groups
      R2769.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2769.weights by decide +kernel]
        exact R2769.endpoints_ok) (sorted_of_strict _ R2769.strict)

theorem row2770 : RowHistogram (V2K14MovingAffine21.part10[2]) := by
  let r := V2K14MovingAffine21.part10[2]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2770.groups R2770.strict
  · rw [show r.sourceIndex = 2814 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2770.tape R2770.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R2770.groups
      R2770.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2770.weights by decide +kernel]
        exact R2770.endpoints_ok) (sorted_of_strict _ R2770.strict)

theorem row2771 : RowHistogram (V2K14MovingAffine21.part10[3]) := by
  let r := V2K14MovingAffine21.part10[3]
  let s := (LargeSpectra.data95.complete LargeSpectra.valid95 LargeSpectra.unique95)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2771.groups R2771.strict
  · rw [show r.sourceIndex = 2815 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2771.tape R2771.word (canonical_masks LargeSpectra.data95 LargeSpectra.valid95 LargeSpectra.unique95 LargeSpectra.Tape095.bits LargeSpectra.Tape095.valid) R2771.groups
      R2771.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2771.weights by decide +kernel]
        exact R2771.endpoints_ok) (sorted_of_strict _ R2771.strict)

theorem row2772 : RowHistogram (V2K14MovingAffine21.part10[4]) := by
  let r := V2K14MovingAffine21.part10[4]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2772.groups R2772.strict
  · rw [show r.sourceIndex = 2816 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2772.tape R2772.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2772.groups
      R2772.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2772.weights by decide +kernel]
        exact R2772.endpoints_ok) (sorted_of_strict _ R2772.strict)

theorem row2773 : RowHistogram (V2K14MovingAffine21.part10[5]) := by
  let r := V2K14MovingAffine21.part10[5]
  let s := (LargeSpectra.data224.complete LargeSpectra.valid224 LargeSpectra.unique224)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2773.groups R2773.strict
  · rw [show r.sourceIndex = 2817 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2773.tape R2773.word (canonical_masks LargeSpectra.data224 LargeSpectra.valid224 LargeSpectra.unique224 LargeSpectra.Tape224.bits LargeSpectra.Tape224.valid) R2773.groups
      R2773.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2773.weights by decide +kernel]
        exact R2773.endpoints_ok) (sorted_of_strict _ R2773.strict)

theorem row2774 : RowHistogram (V2K14MovingAffine21.part10[6]) := by
  let r := V2K14MovingAffine21.part10[6]
  let s := (LargeSpectra.data224.complete LargeSpectra.valid224 LargeSpectra.unique224)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2774.groups R2774.strict
  · rw [show r.sourceIndex = 2818 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2774.tape R2774.word (canonical_masks LargeSpectra.data224 LargeSpectra.valid224 LargeSpectra.unique224 LargeSpectra.Tape224.bits LargeSpectra.Tape224.valid) R2774.groups
      R2774.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2774.weights by decide +kernel]
        exact R2774.endpoints_ok) (sorted_of_strict _ R2774.strict)

theorem row2775 : RowHistogram (V2K14MovingAffine21.part10[7]) := by
  let r := V2K14MovingAffine21.part10[7]
  let s := (LargeSpectra.data97.complete LargeSpectra.valid97 LargeSpectra.unique97)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2775.groups R2775.strict
  · rw [show r.sourceIndex = 2819 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2775.tape R2775.word (canonical_masks LargeSpectra.data97 LargeSpectra.valid97 LargeSpectra.unique97 LargeSpectra.Tape097.bits LargeSpectra.Tape097.valid) R2775.groups
      R2775.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2775.weights by decide +kernel]
        exact R2775.endpoints_ok) (sorted_of_strict _ R2775.strict)

theorem V2K14GroupRows346_covered : ∀ r ∈ V2K14MovingAffine21.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2768
  · exact row2769
  · exact row2770
  · exact row2771
  · exact row2772
  · exact row2773
  · exact row2774
  · exact row2775

end DistinctCycleLengths.V2K14Moving.GroupChecks
