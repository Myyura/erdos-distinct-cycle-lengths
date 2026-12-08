module
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2648
public import DistinctCycleLengths.V2K14LargeTape290
public import DistinctCycleLengths.V2K14GroupEvidence2649
public import DistinctCycleLengths.V2K14GroupEvidence2650
public import DistinctCycleLengths.V2K14LargeTape005
public import DistinctCycleLengths.V2K14GroupEvidence2651
public import DistinctCycleLengths.V2K14LargeTape003
public import DistinctCycleLengths.V2K14GroupEvidence2652
public import DistinctCycleLengths.V2K14LargeTape305
public import DistinctCycleLengths.V2K14GroupEvidence2653
public import DistinctCycleLengths.V2K14LargeTape126
public import DistinctCycleLengths.V2K14GroupEvidence2654
public import DistinctCycleLengths.V2K14LargeTape210
public import DistinctCycleLengths.V2K14GroupEvidence2655

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2648 : RowHistogram (V2K14MovingAffine20.part11[0]) := by
  let r := V2K14MovingAffine20.part11[0]
  let s := (LargeSpectra.data290.complete LargeSpectra.valid290 LargeSpectra.unique290)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2648.groups R2648.strict
  · rw [show r.sourceIndex = 2692 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2648.tape R2648.word (canonical_masks LargeSpectra.data290 LargeSpectra.valid290 LargeSpectra.unique290 LargeSpectra.Tape290.bits LargeSpectra.Tape290.valid) R2648.groups
      R2648.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2648.weights by decide +kernel]
        exact R2648.endpoints_ok) (sorted_of_strict _ R2648.strict)

theorem row2649 : RowHistogram (V2K14MovingAffine20.part11[1]) := by
  let r := V2K14MovingAffine20.part11[1]
  let s := (LargeSpectra.data290.complete LargeSpectra.valid290 LargeSpectra.unique290)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2649.groups R2649.strict
  · rw [show r.sourceIndex = 2693 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2649.tape R2649.word (canonical_masks LargeSpectra.data290 LargeSpectra.valid290 LargeSpectra.unique290 LargeSpectra.Tape290.bits LargeSpectra.Tape290.valid) R2649.groups
      R2649.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2649.weights by decide +kernel]
        exact R2649.endpoints_ok) (sorted_of_strict _ R2649.strict)

theorem row2650 : RowHistogram (V2K14MovingAffine20.part11[2]) := by
  let r := V2K14MovingAffine20.part11[2]
  let s := (LargeSpectra.data5.complete LargeSpectra.valid5 LargeSpectra.unique5)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2650.groups R2650.strict
  · rw [show r.sourceIndex = 2694 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2650.tape R2650.word (canonical_masks LargeSpectra.data5 LargeSpectra.valid5 LargeSpectra.unique5 LargeSpectra.Tape005.bits LargeSpectra.Tape005.valid) R2650.groups
      R2650.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2650.weights by decide +kernel]
        exact R2650.endpoints_ok) (sorted_of_strict _ R2650.strict)

theorem row2651 : RowHistogram (V2K14MovingAffine20.part11[3]) := by
  let r := V2K14MovingAffine20.part11[3]
  let s := (LargeSpectra.data3.complete LargeSpectra.valid3 LargeSpectra.unique3)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2651.groups R2651.strict
  · rw [show r.sourceIndex = 2695 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2651.tape R2651.word (canonical_masks LargeSpectra.data3 LargeSpectra.valid3 LargeSpectra.unique3 LargeSpectra.Tape003.bits LargeSpectra.Tape003.valid) R2651.groups
      R2651.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2651.weights by decide +kernel]
        exact R2651.endpoints_ok) (sorted_of_strict _ R2651.strict)

theorem row2652 : RowHistogram (V2K14MovingAffine20.part11[4]) := by
  let r := V2K14MovingAffine20.part11[4]
  let s := (LargeSpectra.data305.complete LargeSpectra.valid305 LargeSpectra.unique305)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2652.groups R2652.strict
  · rw [show r.sourceIndex = 2696 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2652.tape R2652.word (canonical_masks LargeSpectra.data305 LargeSpectra.valid305 LargeSpectra.unique305 LargeSpectra.Tape305.bits LargeSpectra.Tape305.valid) R2652.groups
      R2652.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2652.weights by decide +kernel]
        exact R2652.endpoints_ok) (sorted_of_strict _ R2652.strict)

theorem row2653 : RowHistogram (V2K14MovingAffine20.part11[5]) := by
  let r := V2K14MovingAffine20.part11[5]
  let s := (LargeSpectra.data126.complete LargeSpectra.valid126 LargeSpectra.unique126)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2653.groups R2653.strict
  · rw [show r.sourceIndex = 2697 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2653.tape R2653.word (canonical_masks LargeSpectra.data126 LargeSpectra.valid126 LargeSpectra.unique126 LargeSpectra.Tape126.bits LargeSpectra.Tape126.valid) R2653.groups
      R2653.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2653.weights by decide +kernel]
        exact R2653.endpoints_ok) (sorted_of_strict _ R2653.strict)

theorem row2654 : RowHistogram (V2K14MovingAffine20.part11[6]) := by
  let r := V2K14MovingAffine20.part11[6]
  let s := (LargeSpectra.data210.complete LargeSpectra.valid210 LargeSpectra.unique210)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2654.groups R2654.strict
  · rw [show r.sourceIndex = 2698 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2654.tape R2654.word (canonical_masks LargeSpectra.data210 LargeSpectra.valid210 LargeSpectra.unique210 LargeSpectra.Tape210.bits LargeSpectra.Tape210.valid) R2654.groups
      R2654.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2654.weights by decide +kernel]
        exact R2654.endpoints_ok) (sorted_of_strict _ R2654.strict)

theorem row2655 : RowHistogram (V2K14MovingAffine20.part11[7]) := by
  let r := V2K14MovingAffine20.part11[7]
  let s := (LargeSpectra.data210.complete LargeSpectra.valid210 LargeSpectra.unique210)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2655.groups R2655.strict
  · rw [show r.sourceIndex = 2699 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2655.tape R2655.word (canonical_masks LargeSpectra.data210 LargeSpectra.valid210 LargeSpectra.unique210 LargeSpectra.Tape210.bits LargeSpectra.Tape210.valid) R2655.groups
      R2655.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2655.weights by decide +kernel]
        exact R2655.endpoints_ok) (sorted_of_strict _ R2655.strict)

theorem V2K14GroupRows331_covered : ∀ r ∈ V2K14MovingAffine20.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2648
  · exact row2649
  · exact row2650
  · exact row2651
  · exact row2652
  · exact row2653
  · exact row2654
  · exact row2655

end DistinctCycleLengths.V2K14Moving.GroupChecks
