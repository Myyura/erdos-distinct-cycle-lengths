module
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2632
public import DistinctCycleLengths.V2K14LargeTape042
public import DistinctCycleLengths.V2K14GroupEvidence2633
public import DistinctCycleLengths.V2K14LargeTape159
public import DistinctCycleLengths.V2K14GroupEvidence2634
public import DistinctCycleLengths.V2K14LargeTape333
public import DistinctCycleLengths.V2K14GroupEvidence2635
public import DistinctCycleLengths.V2K14LargeTape020
public import DistinctCycleLengths.V2K14GroupEvidence2636
public import DistinctCycleLengths.V2K14LargeTape212
public import DistinctCycleLengths.V2K14GroupEvidence2637
public import DistinctCycleLengths.V2K14MidShape052
public import DistinctCycleLengths.V2K14GroupEvidence2638
public import DistinctCycleLengths.V2K14LargeTape249
public import DistinctCycleLengths.V2K14GroupEvidence2639
public import DistinctCycleLengths.V2K14LargeTape239

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2632 : RowHistogram (V2K14MovingAffine20.part9[0]) := by
  let r := V2K14MovingAffine20.part9[0]
  let s := (LargeSpectra.data42.complete LargeSpectra.valid42 LargeSpectra.unique42)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2632.groups R2632.strict
  · rw [show r.sourceIndex = 2676 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2632.tape R2632.word (canonical_masks LargeSpectra.data42 LargeSpectra.valid42 LargeSpectra.unique42 LargeSpectra.Tape042.bits LargeSpectra.Tape042.valid) R2632.groups
      R2632.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2632.weights by decide +kernel]
        exact R2632.endpoints_ok) (sorted_of_strict _ R2632.strict)

theorem row2633 : RowHistogram (V2K14MovingAffine20.part9[1]) := by
  let r := V2K14MovingAffine20.part9[1]
  let s := (LargeSpectra.data159.complete LargeSpectra.valid159 LargeSpectra.unique159)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2633.groups R2633.strict
  · rw [show r.sourceIndex = 2677 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2633.tape R2633.word (canonical_masks LargeSpectra.data159 LargeSpectra.valid159 LargeSpectra.unique159 LargeSpectra.Tape159.bits LargeSpectra.Tape159.valid) R2633.groups
      R2633.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2633.weights by decide +kernel]
        exact R2633.endpoints_ok) (sorted_of_strict _ R2633.strict)

theorem row2634 : RowHistogram (V2K14MovingAffine20.part9[2]) := by
  let r := V2K14MovingAffine20.part9[2]
  let s := (LargeSpectra.data333.complete LargeSpectra.valid333 LargeSpectra.unique333)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2634.groups R2634.strict
  · rw [show r.sourceIndex = 2678 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2634.tape R2634.word (canonical_masks LargeSpectra.data333 LargeSpectra.valid333 LargeSpectra.unique333 LargeSpectra.Tape333.bits LargeSpectra.Tape333.valid) R2634.groups
      R2634.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2634.weights by decide +kernel]
        exact R2634.endpoints_ok) (sorted_of_strict _ R2634.strict)

theorem row2635 : RowHistogram (V2K14MovingAffine20.part9[3]) := by
  let r := V2K14MovingAffine20.part9[3]
  let s := (LargeSpectra.data20.complete LargeSpectra.valid20 LargeSpectra.unique20)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2635.groups R2635.strict
  · rw [show r.sourceIndex = 2679 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2635.tape R2635.word (canonical_masks LargeSpectra.data20 LargeSpectra.valid20 LargeSpectra.unique20 LargeSpectra.Tape020.bits LargeSpectra.Tape020.valid) R2635.groups
      R2635.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2635.weights by decide +kernel]
        exact R2635.endpoints_ok) (sorted_of_strict _ R2635.strict)

theorem row2636 : RowHistogram (V2K14MovingAffine20.part9[4]) := by
  let r := V2K14MovingAffine20.part9[4]
  let s := (LargeSpectra.data212.complete LargeSpectra.valid212 LargeSpectra.unique212)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2636.groups R2636.strict
  · rw [show r.sourceIndex = 2680 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2636.tape R2636.word (canonical_masks LargeSpectra.data212 LargeSpectra.valid212 LargeSpectra.unique212 LargeSpectra.Tape212.bits LargeSpectra.Tape212.valid) R2636.groups
      R2636.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2636.weights by decide +kernel]
        exact R2636.endpoints_ok) (sorted_of_strict _ R2636.strict)

theorem row2637 : RowHistogram (V2K14MovingAffine20.part9[5]) := by
  let r := V2K14MovingAffine20.part9[5]
  let s := MidSpectra.shape52
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2637.groups R2637.strict
  · rw [show r.sourceIndex = 2681 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2637.tape R2637.word (explicit_masks _) R2637.groups
      R2637.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2637.weights by decide +kernel]
        exact R2637.endpoints_ok) (sorted_of_strict _ R2637.strict)

theorem row2638 : RowHistogram (V2K14MovingAffine20.part9[6]) := by
  let r := V2K14MovingAffine20.part9[6]
  let s := (LargeSpectra.data249.complete LargeSpectra.valid249 LargeSpectra.unique249)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2638.groups R2638.strict
  · rw [show r.sourceIndex = 2682 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2638.tape R2638.word (canonical_masks LargeSpectra.data249 LargeSpectra.valid249 LargeSpectra.unique249 LargeSpectra.Tape249.bits LargeSpectra.Tape249.valid) R2638.groups
      R2638.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2638.weights by decide +kernel]
        exact R2638.endpoints_ok) (sorted_of_strict _ R2638.strict)

theorem row2639 : RowHistogram (V2K14MovingAffine20.part9[7]) := by
  let r := V2K14MovingAffine20.part9[7]
  let s := (LargeSpectra.data239.complete LargeSpectra.valid239 LargeSpectra.unique239)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2639.groups R2639.strict
  · rw [show r.sourceIndex = 2683 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2639.tape R2639.word (canonical_masks LargeSpectra.data239 LargeSpectra.valid239 LargeSpectra.unique239 LargeSpectra.Tape239.bits LargeSpectra.Tape239.valid) R2639.groups
      R2639.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2639.weights by decide +kernel]
        exact R2639.endpoints_ok) (sorted_of_strict _ R2639.strict)

theorem V2K14GroupRows329_covered : ∀ r ∈ V2K14MovingAffine20.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2632
  · exact row2633
  · exact row2634
  · exact row2635
  · exact row2636
  · exact row2637
  · exact row2638
  · exact row2639

end DistinctCycleLengths.V2K14Moving.GroupChecks
