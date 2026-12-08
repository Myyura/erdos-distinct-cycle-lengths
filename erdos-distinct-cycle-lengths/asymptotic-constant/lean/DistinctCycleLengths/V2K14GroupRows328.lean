module
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2624
public import DistinctCycleLengths.V2K14LargeTape343
public import DistinctCycleLengths.V2K14GroupEvidence2625
public import DistinctCycleLengths.V2K14LargeTape252
public import DistinctCycleLengths.V2K14GroupEvidence2626
public import DistinctCycleLengths.V2K14LargeTape237
public import DistinctCycleLengths.V2K14GroupEvidence2627
public import DistinctCycleLengths.V2K14LargeTape332
public import DistinctCycleLengths.V2K14GroupEvidence2628
public import DistinctCycleLengths.V2K14MidShape057
public import DistinctCycleLengths.V2K14GroupEvidence2629
public import DistinctCycleLengths.V2K14LargeTape017
public import DistinctCycleLengths.V2K14GroupEvidence2630
public import DistinctCycleLengths.V2K14LargeTape027
public import DistinctCycleLengths.V2K14GroupEvidence2631
public import DistinctCycleLengths.V2K14LargeTape031

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2624 : RowHistogram (V2K14MovingAffine20.part8[0]) := by
  let r := V2K14MovingAffine20.part8[0]
  let s := (LargeSpectra.data343.complete LargeSpectra.valid343 LargeSpectra.unique343)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2624.groups R2624.strict
  · rw [show r.sourceIndex = 2668 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 4096 R2624.tape R2624.word (canonical_masks LargeSpectra.data343 LargeSpectra.valid343 LargeSpectra.unique343 LargeSpectra.Tape343.bits LargeSpectra.Tape343.valid) R2624.groups
      R2624.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2624.weights by decide +kernel]
        exact R2624.endpoints_ok) (sorted_of_strict _ R2624.strict)

theorem row2625 : RowHistogram (V2K14MovingAffine20.part8[1]) := by
  let r := V2K14MovingAffine20.part8[1]
  let s := (LargeSpectra.data252.complete LargeSpectra.valid252 LargeSpectra.unique252)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2625.groups R2625.strict
  · rw [show r.sourceIndex = 2669 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2625.tape R2625.word (canonical_masks LargeSpectra.data252 LargeSpectra.valid252 LargeSpectra.unique252 LargeSpectra.Tape252.bits LargeSpectra.Tape252.valid) R2625.groups
      R2625.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2625.weights by decide +kernel]
        exact R2625.endpoints_ok) (sorted_of_strict _ R2625.strict)

theorem row2626 : RowHistogram (V2K14MovingAffine20.part8[2]) := by
  let r := V2K14MovingAffine20.part8[2]
  let s := (LargeSpectra.data237.complete LargeSpectra.valid237 LargeSpectra.unique237)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2626.groups R2626.strict
  · rw [show r.sourceIndex = 2670 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2626.tape R2626.word (canonical_masks LargeSpectra.data237 LargeSpectra.valid237 LargeSpectra.unique237 LargeSpectra.Tape237.bits LargeSpectra.Tape237.valid) R2626.groups
      R2626.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2626.weights by decide +kernel]
        exact R2626.endpoints_ok) (sorted_of_strict _ R2626.strict)

theorem row2627 : RowHistogram (V2K14MovingAffine20.part8[3]) := by
  let r := V2K14MovingAffine20.part8[3]
  let s := (LargeSpectra.data332.complete LargeSpectra.valid332 LargeSpectra.unique332)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2627.groups R2627.strict
  · rw [show r.sourceIndex = 2671 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2627.tape R2627.word (canonical_masks LargeSpectra.data332 LargeSpectra.valid332 LargeSpectra.unique332 LargeSpectra.Tape332.bits LargeSpectra.Tape332.valid) R2627.groups
      R2627.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2627.weights by decide +kernel]
        exact R2627.endpoints_ok) (sorted_of_strict _ R2627.strict)

theorem row2628 : RowHistogram (V2K14MovingAffine20.part8[4]) := by
  let r := V2K14MovingAffine20.part8[4]
  let s := MidSpectra.shape57
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2628.groups R2628.strict
  · rw [show r.sourceIndex = 2672 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2628.tape R2628.word (explicit_masks _) R2628.groups
      R2628.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2628.weights by decide +kernel]
        exact R2628.endpoints_ok) (sorted_of_strict _ R2628.strict)

theorem row2629 : RowHistogram (V2K14MovingAffine20.part8[5]) := by
  let r := V2K14MovingAffine20.part8[5]
  let s := (LargeSpectra.data17.complete LargeSpectra.valid17 LargeSpectra.unique17)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2629.groups R2629.strict
  · rw [show r.sourceIndex = 2673 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2629.tape R2629.word (canonical_masks LargeSpectra.data17 LargeSpectra.valid17 LargeSpectra.unique17 LargeSpectra.Tape017.bits LargeSpectra.Tape017.valid) R2629.groups
      R2629.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2629.weights by decide +kernel]
        exact R2629.endpoints_ok) (sorted_of_strict _ R2629.strict)

theorem row2630 : RowHistogram (V2K14MovingAffine20.part8[6]) := by
  let r := V2K14MovingAffine20.part8[6]
  let s := (LargeSpectra.data27.complete LargeSpectra.valid27 LargeSpectra.unique27)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2630.groups R2630.strict
  · rw [show r.sourceIndex = 2674 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2630.tape R2630.word (canonical_masks LargeSpectra.data27 LargeSpectra.valid27 LargeSpectra.unique27 LargeSpectra.Tape027.bits LargeSpectra.Tape027.valid) R2630.groups
      R2630.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2630.weights by decide +kernel]
        exact R2630.endpoints_ok) (sorted_of_strict _ R2630.strict)

theorem row2631 : RowHistogram (V2K14MovingAffine20.part8[7]) := by
  let r := V2K14MovingAffine20.part8[7]
  let s := (LargeSpectra.data31.complete LargeSpectra.valid31 LargeSpectra.unique31)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2631.groups R2631.strict
  · rw [show r.sourceIndex = 2675 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2631.tape R2631.word (canonical_masks LargeSpectra.data31 LargeSpectra.valid31 LargeSpectra.unique31 LargeSpectra.Tape031.bits LargeSpectra.Tape031.valid) R2631.groups
      R2631.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2631.weights by decide +kernel]
        exact R2631.endpoints_ok) (sorted_of_strict _ R2631.strict)

theorem V2K14GroupRows328_covered : ∀ r ∈ V2K14MovingAffine20.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2624
  · exact row2625
  · exact row2626
  · exact row2627
  · exact row2628
  · exact row2629
  · exact row2630
  · exact row2631

end DistinctCycleLengths.V2K14Moving.GroupChecks
