module
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2640
public import DistinctCycleLengths.V2K14MidShape069
public import DistinctCycleLengths.V2K14GroupEvidence2641
public import DistinctCycleLengths.V2K14MidShape023
public import DistinctCycleLengths.V2K14GroupEvidence2642
public import DistinctCycleLengths.V2K14GroupEvidence2643
public import DistinctCycleLengths.V2K14LargeTape018
public import DistinctCycleLengths.V2K14GroupEvidence2644
public import DistinctCycleLengths.V2K14LargeTape014
public import DistinctCycleLengths.V2K14GroupEvidence2645
public import DistinctCycleLengths.V2K14LargeTape255
public import DistinctCycleLengths.V2K14GroupEvidence2646
public import DistinctCycleLengths.V2K14LargeTape009
public import DistinctCycleLengths.V2K14GroupEvidence2647

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2640 : RowHistogram (V2K14MovingAffine20.part10[0]) := by
  let r := V2K14MovingAffine20.part10[0]
  let s := MidSpectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2640.groups R2640.strict
  · rw [show r.sourceIndex = 2684 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2640.tape R2640.word (explicit_masks _) R2640.groups
      R2640.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2640.weights by decide +kernel]
        exact R2640.endpoints_ok) (sorted_of_strict _ R2640.strict)

theorem row2641 : RowHistogram (V2K14MovingAffine20.part10[1]) := by
  let r := V2K14MovingAffine20.part10[1]
  let s := MidSpectra.shape23
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2641.groups R2641.strict
  · rw [show r.sourceIndex = 2685 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2641.tape R2641.word (explicit_masks _) R2641.groups
      R2641.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2641.weights by decide +kernel]
        exact R2641.endpoints_ok) (sorted_of_strict _ R2641.strict)

theorem row2642 : RowHistogram (V2K14MovingAffine20.part10[2]) := by
  let r := V2K14MovingAffine20.part10[2]
  let s := MidSpectra.shape23
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2642.groups R2642.strict
  · rw [show r.sourceIndex = 2686 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2642.tape R2642.word (explicit_masks _) R2642.groups
      R2642.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2642.weights by decide +kernel]
        exact R2642.endpoints_ok) (sorted_of_strict _ R2642.strict)

theorem row2643 : RowHistogram (V2K14MovingAffine20.part10[3]) := by
  let r := V2K14MovingAffine20.part10[3]
  let s := (LargeSpectra.data18.complete LargeSpectra.valid18 LargeSpectra.unique18)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2643.groups R2643.strict
  · rw [show r.sourceIndex = 2687 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2643.tape R2643.word (canonical_masks LargeSpectra.data18 LargeSpectra.valid18 LargeSpectra.unique18 LargeSpectra.Tape018.bits LargeSpectra.Tape018.valid) R2643.groups
      R2643.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2643.weights by decide +kernel]
        exact R2643.endpoints_ok) (sorted_of_strict _ R2643.strict)

theorem row2644 : RowHistogram (V2K14MovingAffine20.part10[4]) := by
  let r := V2K14MovingAffine20.part10[4]
  let s := (LargeSpectra.data14.complete LargeSpectra.valid14 LargeSpectra.unique14)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2644.groups R2644.strict
  · rw [show r.sourceIndex = 2688 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2644.tape R2644.word (canonical_masks LargeSpectra.data14 LargeSpectra.valid14 LargeSpectra.unique14 LargeSpectra.Tape014.bits LargeSpectra.Tape014.valid) R2644.groups
      R2644.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2644.weights by decide +kernel]
        exact R2644.endpoints_ok) (sorted_of_strict _ R2644.strict)

theorem row2645 : RowHistogram (V2K14MovingAffine20.part10[5]) := by
  let r := V2K14MovingAffine20.part10[5]
  let s := (LargeSpectra.data255.complete LargeSpectra.valid255 LargeSpectra.unique255)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2645.groups R2645.strict
  · rw [show r.sourceIndex = 2689 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2645.tape R2645.word (canonical_masks LargeSpectra.data255 LargeSpectra.valid255 LargeSpectra.unique255 LargeSpectra.Tape255.bits LargeSpectra.Tape255.valid) R2645.groups
      R2645.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2645.weights by decide +kernel]
        exact R2645.endpoints_ok) (sorted_of_strict _ R2645.strict)

theorem row2646 : RowHistogram (V2K14MovingAffine20.part10[6]) := by
  let r := V2K14MovingAffine20.part10[6]
  let s := (LargeSpectra.data9.complete LargeSpectra.valid9 LargeSpectra.unique9)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2646.groups R2646.strict
  · rw [show r.sourceIndex = 2690 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2646.tape R2646.word (canonical_masks LargeSpectra.data9 LargeSpectra.valid9 LargeSpectra.unique9 LargeSpectra.Tape009.bits LargeSpectra.Tape009.valid) R2646.groups
      R2646.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2646.weights by decide +kernel]
        exact R2646.endpoints_ok) (sorted_of_strict _ R2646.strict)

theorem row2647 : RowHistogram (V2K14MovingAffine20.part10[7]) := by
  let r := V2K14MovingAffine20.part10[7]
  let s := (LargeSpectra.data9.complete LargeSpectra.valid9 LargeSpectra.unique9)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2647.groups R2647.strict
  · rw [show r.sourceIndex = 2691 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2647.tape R2647.word (canonical_masks LargeSpectra.data9 LargeSpectra.valid9 LargeSpectra.unique9 LargeSpectra.Tape009.bits LargeSpectra.Tape009.valid) R2647.groups
      R2647.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2647.weights by decide +kernel]
        exact R2647.endpoints_ok) (sorted_of_strict _ R2647.strict)

theorem V2K14GroupRows330_covered : ∀ r ∈ V2K14MovingAffine20.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2640
  · exact row2641
  · exact row2642
  · exact row2643
  · exact row2644
  · exact row2645
  · exact row2646
  · exact row2647

end DistinctCycleLengths.V2K14Moving.GroupChecks
