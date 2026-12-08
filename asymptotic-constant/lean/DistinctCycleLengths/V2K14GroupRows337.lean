module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2696
public import DistinctCycleLengths.V2K14LargeTape263
public import DistinctCycleLengths.V2K14GroupEvidence2697
public import DistinctCycleLengths.V2K14LargeTape365
public import DistinctCycleLengths.V2K14GroupEvidence2698
public import DistinctCycleLengths.V2K14MidShape106
public import DistinctCycleLengths.V2K14GroupEvidence2699
public import DistinctCycleLengths.V2K14LargeTape098
public import DistinctCycleLengths.V2K14GroupEvidence2700
public import DistinctCycleLengths.V2K14LargeTape322
public import DistinctCycleLengths.V2K14GroupEvidence2701
public import DistinctCycleLengths.V2K14LargeTape285
public import DistinctCycleLengths.V2K14GroupEvidence2702
public import DistinctCycleLengths.V2K14LargeTape072
public import DistinctCycleLengths.V2K14GroupEvidence2703
public import DistinctCycleLengths.V2K14LargeTape099

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2696 : RowHistogram (V2K14MovingAffine21.part1[0]) := by
  let r := V2K14MovingAffine21.part1[0]
  let s := (LargeSpectra.data263.complete LargeSpectra.valid263 LargeSpectra.unique263)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2696.groups R2696.strict
  · rw [show r.sourceIndex = 2740 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2696.tape R2696.word (canonical_masks LargeSpectra.data263 LargeSpectra.valid263 LargeSpectra.unique263 LargeSpectra.Tape263.bits LargeSpectra.Tape263.valid) R2696.groups
      R2696.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2696.weights by decide +kernel]
        exact R2696.endpoints_ok) (sorted_of_strict _ R2696.strict)

theorem row2697 : RowHistogram (V2K14MovingAffine21.part1[1]) := by
  let r := V2K14MovingAffine21.part1[1]
  let s := (LargeSpectra.data365.complete LargeSpectra.valid365 LargeSpectra.unique365)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2697.groups R2697.strict
  · rw [show r.sourceIndex = 2741 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 8192 R2697.tape R2697.word (canonical_masks LargeSpectra.data365 LargeSpectra.valid365 LargeSpectra.unique365 LargeSpectra.Tape365.bits LargeSpectra.Tape365.valid) R2697.groups
      R2697.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2697.weights by decide +kernel]
        exact R2697.endpoints_ok) (sorted_of_strict _ R2697.strict)

theorem row2698 : RowHistogram (V2K14MovingAffine21.part1[2]) := by
  let r := V2K14MovingAffine21.part1[2]
  let s := MidSpectra.shape106
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2698.groups R2698.strict
  · rw [show r.sourceIndex = 2742 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2698.tape R2698.word (explicit_masks _) R2698.groups
      R2698.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2698.weights by decide +kernel]
        exact R2698.endpoints_ok) (sorted_of_strict _ R2698.strict)

theorem row2699 : RowHistogram (V2K14MovingAffine21.part1[3]) := by
  let r := V2K14MovingAffine21.part1[3]
  let s := (LargeSpectra.data98.complete LargeSpectra.valid98 LargeSpectra.unique98)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2699.groups R2699.strict
  · rw [show r.sourceIndex = 2743 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2699.tape R2699.word (canonical_masks LargeSpectra.data98 LargeSpectra.valid98 LargeSpectra.unique98 LargeSpectra.Tape098.bits LargeSpectra.Tape098.valid) R2699.groups
      R2699.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2699.weights by decide +kernel]
        exact R2699.endpoints_ok) (sorted_of_strict _ R2699.strict)

theorem row2700 : RowHistogram (V2K14MovingAffine21.part1[4]) := by
  let r := V2K14MovingAffine21.part1[4]
  let s := (LargeSpectra.data322.complete LargeSpectra.valid322 LargeSpectra.unique322)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2700.groups R2700.strict
  · rw [show r.sourceIndex = 2744 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2700.tape R2700.word (canonical_masks LargeSpectra.data322 LargeSpectra.valid322 LargeSpectra.unique322 LargeSpectra.Tape322.bits LargeSpectra.Tape322.valid) R2700.groups
      R2700.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2700.weights by decide +kernel]
        exact R2700.endpoints_ok) (sorted_of_strict _ R2700.strict)

theorem row2701 : RowHistogram (V2K14MovingAffine21.part1[5]) := by
  let r := V2K14MovingAffine21.part1[5]
  let s := (LargeSpectra.data285.complete LargeSpectra.valid285 LargeSpectra.unique285)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2701.groups R2701.strict
  · rw [show r.sourceIndex = 2745 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2701.tape R2701.word (canonical_masks LargeSpectra.data285 LargeSpectra.valid285 LargeSpectra.unique285 LargeSpectra.Tape285.bits LargeSpectra.Tape285.valid) R2701.groups
      R2701.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2701.weights by decide +kernel]
        exact R2701.endpoints_ok) (sorted_of_strict _ R2701.strict)

theorem row2702 : RowHistogram (V2K14MovingAffine21.part1[6]) := by
  let r := V2K14MovingAffine21.part1[6]
  let s := (LargeSpectra.data72.complete LargeSpectra.valid72 LargeSpectra.unique72)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2702.groups R2702.strict
  · rw [show r.sourceIndex = 2746 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2702.tape R2702.word (canonical_masks LargeSpectra.data72 LargeSpectra.valid72 LargeSpectra.unique72 LargeSpectra.Tape072.bits LargeSpectra.Tape072.valid) R2702.groups
      R2702.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2702.weights by decide +kernel]
        exact R2702.endpoints_ok) (sorted_of_strict _ R2702.strict)

theorem row2703 : RowHistogram (V2K14MovingAffine21.part1[7]) := by
  let r := V2K14MovingAffine21.part1[7]
  let s := (LargeSpectra.data99.complete LargeSpectra.valid99 LargeSpectra.unique99)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2703.groups R2703.strict
  · rw [show r.sourceIndex = 2747 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2703.tape R2703.word (canonical_masks LargeSpectra.data99 LargeSpectra.valid99 LargeSpectra.unique99 LargeSpectra.Tape099.bits LargeSpectra.Tape099.valid) R2703.groups
      R2703.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2703.weights by decide +kernel]
        exact R2703.endpoints_ok) (sorted_of_strict _ R2703.strict)

theorem V2K14GroupRows337_covered : ∀ r ∈ V2K14MovingAffine21.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2696
  · exact row2697
  · exact row2698
  · exact row2699
  · exact row2700
  · exact row2701
  · exact row2702
  · exact row2703

end DistinctCycleLengths.V2K14Moving.GroupChecks
