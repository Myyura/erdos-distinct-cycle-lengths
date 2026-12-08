module
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2656
public import DistinctCycleLengths.V2K14LargeTape123
public import DistinctCycleLengths.V2K14GroupEvidence2657
public import DistinctCycleLengths.V2K14LargeTape111
public import DistinctCycleLengths.V2K14GroupEvidence2658
public import DistinctCycleLengths.V2K14LargeTape139
public import DistinctCycleLengths.V2K14GroupEvidence2659
public import DistinctCycleLengths.V2K14LargeTape117
public import DistinctCycleLengths.V2K14GroupEvidence2660
public import DistinctCycleLengths.V2K14LargeTape177
public import DistinctCycleLengths.V2K14GroupEvidence2661
public import DistinctCycleLengths.V2K14LargeTape053
public import DistinctCycleLengths.V2K14GroupEvidence2662
public import DistinctCycleLengths.V2K14GroupEvidence2663

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2656 : RowHistogram (V2K14MovingAffine20.part12[0]) := by
  let r := V2K14MovingAffine20.part12[0]
  let s := (LargeSpectra.data123.complete LargeSpectra.valid123 LargeSpectra.unique123)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2656.groups R2656.strict
  · rw [show r.sourceIndex = 2700 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2656.tape R2656.word (canonical_masks LargeSpectra.data123 LargeSpectra.valid123 LargeSpectra.unique123 LargeSpectra.Tape123.bits LargeSpectra.Tape123.valid) R2656.groups
      R2656.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2656.weights by decide +kernel]
        exact R2656.endpoints_ok) (sorted_of_strict _ R2656.strict)

theorem row2657 : RowHistogram (V2K14MovingAffine20.part12[1]) := by
  let r := V2K14MovingAffine20.part12[1]
  let s := (LargeSpectra.data111.complete LargeSpectra.valid111 LargeSpectra.unique111)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2657.groups R2657.strict
  · rw [show r.sourceIndex = 2701 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2657.tape R2657.word (canonical_masks LargeSpectra.data111 LargeSpectra.valid111 LargeSpectra.unique111 LargeSpectra.Tape111.bits LargeSpectra.Tape111.valid) R2657.groups
      R2657.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2657.weights by decide +kernel]
        exact R2657.endpoints_ok) (sorted_of_strict _ R2657.strict)

theorem row2658 : RowHistogram (V2K14MovingAffine20.part12[2]) := by
  let r := V2K14MovingAffine20.part12[2]
  let s := (LargeSpectra.data139.complete LargeSpectra.valid139 LargeSpectra.unique139)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2658.groups R2658.strict
  · rw [show r.sourceIndex = 2702 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2658.tape R2658.word (canonical_masks LargeSpectra.data139 LargeSpectra.valid139 LargeSpectra.unique139 LargeSpectra.Tape139.bits LargeSpectra.Tape139.valid) R2658.groups
      R2658.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2658.weights by decide +kernel]
        exact R2658.endpoints_ok) (sorted_of_strict _ R2658.strict)

theorem row2659 : RowHistogram (V2K14MovingAffine20.part12[3]) := by
  let r := V2K14MovingAffine20.part12[3]
  let s := (LargeSpectra.data117.complete LargeSpectra.valid117 LargeSpectra.unique117)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2659.groups R2659.strict
  · rw [show r.sourceIndex = 2703 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2659.tape R2659.word (canonical_masks LargeSpectra.data117 LargeSpectra.valid117 LargeSpectra.unique117 LargeSpectra.Tape117.bits LargeSpectra.Tape117.valid) R2659.groups
      R2659.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2659.weights by decide +kernel]
        exact R2659.endpoints_ok) (sorted_of_strict _ R2659.strict)

theorem row2660 : RowHistogram (V2K14MovingAffine20.part12[4]) := by
  let r := V2K14MovingAffine20.part12[4]
  let s := (LargeSpectra.data177.complete LargeSpectra.valid177 LargeSpectra.unique177)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2660.groups R2660.strict
  · rw [show r.sourceIndex = 2704 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2660.tape R2660.word (canonical_masks LargeSpectra.data177 LargeSpectra.valid177 LargeSpectra.unique177 LargeSpectra.Tape177.bits LargeSpectra.Tape177.valid) R2660.groups
      R2660.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2660.weights by decide +kernel]
        exact R2660.endpoints_ok) (sorted_of_strict _ R2660.strict)

theorem row2661 : RowHistogram (V2K14MovingAffine20.part12[5]) := by
  let r := V2K14MovingAffine20.part12[5]
  let s := (LargeSpectra.data53.complete LargeSpectra.valid53 LargeSpectra.unique53)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2661.groups R2661.strict
  · rw [show r.sourceIndex = 2705 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2661.tape R2661.word (canonical_masks LargeSpectra.data53 LargeSpectra.valid53 LargeSpectra.unique53 LargeSpectra.Tape053.bits LargeSpectra.Tape053.valid) R2661.groups
      R2661.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2661.weights by decide +kernel]
        exact R2661.endpoints_ok) (sorted_of_strict _ R2661.strict)

theorem row2662 : RowHistogram (V2K14MovingAffine20.part12[6]) := by
  let r := V2K14MovingAffine20.part12[6]
  let s := (LargeSpectra.data53.complete LargeSpectra.valid53 LargeSpectra.unique53)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2662.groups R2662.strict
  · rw [show r.sourceIndex = 2706 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2662.tape R2662.word (canonical_masks LargeSpectra.data53 LargeSpectra.valid53 LargeSpectra.unique53 LargeSpectra.Tape053.bits LargeSpectra.Tape053.valid) R2662.groups
      R2662.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2662.weights by decide +kernel]
        exact R2662.endpoints_ok) (sorted_of_strict _ R2662.strict)

theorem row2663 : RowHistogram (V2K14MovingAffine20.part12[7]) := by
  let r := V2K14MovingAffine20.part12[7]
  let s := (LargeSpectra.data53.complete LargeSpectra.valid53 LargeSpectra.unique53)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2663.groups R2663.strict
  · rw [show r.sourceIndex = 2707 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2663.tape R2663.word (canonical_masks LargeSpectra.data53 LargeSpectra.valid53 LargeSpectra.unique53 LargeSpectra.Tape053.bits LargeSpectra.Tape053.valid) R2663.groups
      R2663.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2663.weights by decide +kernel]
        exact R2663.endpoints_ok) (sorted_of_strict _ R2663.strict)

theorem V2K14GroupRows332_covered : ∀ r ∈ V2K14MovingAffine20.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2656
  · exact row2657
  · exact row2658
  · exact row2659
  · exact row2660
  · exact row2661
  · exact row2662
  · exact row2663

end DistinctCycleLengths.V2K14Moving.GroupChecks
