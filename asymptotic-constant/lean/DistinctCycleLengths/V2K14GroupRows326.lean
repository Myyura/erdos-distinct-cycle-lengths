module
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2608
public import DistinctCycleLengths.V2K14MidShape105
public import DistinctCycleLengths.V2K14GroupEvidence2609
public import DistinctCycleLengths.V2K14GroupEvidence2610
public import DistinctCycleLengths.V2K14MidShape010
public import DistinctCycleLengths.V2K14GroupEvidence2611
public import DistinctCycleLengths.V2K14MidShape024
public import DistinctCycleLengths.V2K14GroupEvidence2612
public import DistinctCycleLengths.V2K14GroupEvidence2613
public import DistinctCycleLengths.V2K14GroupEvidence2614
public import DistinctCycleLengths.V2K14LargeTape309
public import DistinctCycleLengths.V2K14GroupEvidence2615
public import DistinctCycleLengths.V2K14LargeTape345

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2608 : RowHistogram (V2K14MovingAffine20.part6[0]) := by
  let r := V2K14MovingAffine20.part6[0]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2608.groups R2608.strict
  · rw [show r.sourceIndex = 2652 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2608.tape R2608.word (explicit_masks _) R2608.groups
      R2608.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2608.weights by decide +kernel]
        exact R2608.endpoints_ok) (sorted_of_strict _ R2608.strict)

theorem row2609 : RowHistogram (V2K14MovingAffine20.part6[1]) := by
  let r := V2K14MovingAffine20.part6[1]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2609.groups R2609.strict
  · rw [show r.sourceIndex = 2653 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2609.tape R2609.word (explicit_masks _) R2609.groups
      R2609.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2609.weights by decide +kernel]
        exact R2609.endpoints_ok) (sorted_of_strict _ R2609.strict)

theorem row2610 : RowHistogram (V2K14MovingAffine20.part6[2]) := by
  let r := V2K14MovingAffine20.part6[2]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2610.groups R2610.strict
  · rw [show r.sourceIndex = 2654 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2610.tape R2610.word (explicit_masks _) R2610.groups
      R2610.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2610.weights by decide +kernel]
        exact R2610.endpoints_ok) (sorted_of_strict _ R2610.strict)

theorem row2611 : RowHistogram (V2K14MovingAffine20.part6[3]) := by
  let r := V2K14MovingAffine20.part6[3]
  let s := MidSpectra.shape24
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2611.groups R2611.strict
  · rw [show r.sourceIndex = 2655 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 95 R2611.tape R2611.word (explicit_masks _) R2611.groups
      R2611.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2611.weights by decide +kernel]
        exact R2611.endpoints_ok) (sorted_of_strict _ R2611.strict)

theorem row2612 : RowHistogram (V2K14MovingAffine20.part6[4]) := by
  let r := V2K14MovingAffine20.part6[4]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2612.groups R2612.strict
  · rw [show r.sourceIndex = 2656 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2612.tape R2612.word (explicit_masks _) R2612.groups
      R2612.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2612.weights by decide +kernel]
        exact R2612.endpoints_ok) (sorted_of_strict _ R2612.strict)

theorem row2613 : RowHistogram (V2K14MovingAffine20.part6[5]) := by
  let r := V2K14MovingAffine20.part6[5]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2613.groups R2613.strict
  · rw [show r.sourceIndex = 2657 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2613.tape R2613.word (explicit_masks _) R2613.groups
      R2613.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2613.weights by decide +kernel]
        exact R2613.endpoints_ok) (sorted_of_strict _ R2613.strict)

theorem row2614 : RowHistogram (V2K14MovingAffine20.part6[6]) := by
  let r := V2K14MovingAffine20.part6[6]
  let s := (LargeSpectra.data309.complete LargeSpectra.valid309 LargeSpectra.unique309)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2614.groups R2614.strict
  · rw [show r.sourceIndex = 2658 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2614.tape R2614.word (canonical_masks LargeSpectra.data309 LargeSpectra.valid309 LargeSpectra.unique309 LargeSpectra.Tape309.bits LargeSpectra.Tape309.valid) R2614.groups
      R2614.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2614.weights by decide +kernel]
        exact R2614.endpoints_ok) (sorted_of_strict _ R2614.strict)

theorem row2615 : RowHistogram (V2K14MovingAffine20.part6[7]) := by
  let r := V2K14MovingAffine20.part6[7]
  let s := (LargeSpectra.data345.complete LargeSpectra.valid345 LargeSpectra.unique345)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2615.groups R2615.strict
  · rw [show r.sourceIndex = 2659 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 4096 R2615.tape R2615.word (canonical_masks LargeSpectra.data345 LargeSpectra.valid345 LargeSpectra.unique345 LargeSpectra.Tape345.bits LargeSpectra.Tape345.valid) R2615.groups
      R2615.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2615.weights by decide +kernel]
        exact R2615.endpoints_ok) (sorted_of_strict _ R2615.strict)

theorem V2K14GroupRows326_covered : ∀ r ∈ V2K14MovingAffine20.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2608
  · exact row2609
  · exact row2610
  · exact row2611
  · exact row2612
  · exact row2613
  · exact row2614
  · exact row2615

end DistinctCycleLengths.V2K14Moving.GroupChecks
