module
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2560
public import DistinctCycleLengths.V2K14MidShape061
public import DistinctCycleLengths.V2K14GroupEvidence2561
public import DistinctCycleLengths.V2K14MidShape081
public import DistinctCycleLengths.V2K14GroupEvidence2562
public import DistinctCycleLengths.V2K14GroupEvidence2563
public import DistinctCycleLengths.V2K14LargeTape023
public import DistinctCycleLengths.V2K14GroupEvidence2564
public import DistinctCycleLengths.V2K14GroupEvidence2565
public import DistinctCycleLengths.V2K14GroupEvidence2566
public import DistinctCycleLengths.V2K14LargeTape060
public import DistinctCycleLengths.V2K14GroupEvidence2567
public import DistinctCycleLengths.V2K14MidShape128

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2560 : RowHistogram (V2K14MovingAffine20.part0[0]) := by
  let r := V2K14MovingAffine20.part0[0]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2560.groups R2560.strict
  · rw [show r.sourceIndex = 2604 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2560.tape R2560.word (explicit_masks _) R2560.groups
      R2560.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2560.weights by decide +kernel]
        exact R2560.endpoints_ok) (sorted_of_strict _ R2560.strict)

theorem row2561 : RowHistogram (V2K14MovingAffine20.part0[1]) := by
  let r := V2K14MovingAffine20.part0[1]
  let s := MidSpectra.shape81
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2561.groups R2561.strict
  · rw [show r.sourceIndex = 2605 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2561.tape R2561.word (explicit_masks _) R2561.groups
      R2561.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2561.weights by decide +kernel]
        exact R2561.endpoints_ok) (sorted_of_strict _ R2561.strict)

theorem row2562 : RowHistogram (V2K14MovingAffine20.part0[2]) := by
  let r := V2K14MovingAffine20.part0[2]
  let s := MidSpectra.shape81
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2562.groups R2562.strict
  · rw [show r.sourceIndex = 2606 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2562.tape R2562.word (explicit_masks _) R2562.groups
      R2562.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2562.weights by decide +kernel]
        exact R2562.endpoints_ok) (sorted_of_strict _ R2562.strict)

theorem row2563 : RowHistogram (V2K14MovingAffine20.part0[3]) := by
  let r := V2K14MovingAffine20.part0[3]
  let s := (LargeSpectra.data23.complete LargeSpectra.valid23 LargeSpectra.unique23)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2563.groups R2563.strict
  · rw [show r.sourceIndex = 2607 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2563.tape R2563.word (canonical_masks LargeSpectra.data23 LargeSpectra.valid23 LargeSpectra.unique23 LargeSpectra.Tape023.bits LargeSpectra.Tape023.valid) R2563.groups
      R2563.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2563.weights by decide +kernel]
        exact R2563.endpoints_ok) (sorted_of_strict _ R2563.strict)

theorem row2564 : RowHistogram (V2K14MovingAffine20.part0[4]) := by
  let r := V2K14MovingAffine20.part0[4]
  let s := MidSpectra.shape81
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2564.groups R2564.strict
  · rw [show r.sourceIndex = 2608 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2564.tape R2564.word (explicit_masks _) R2564.groups
      R2564.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2564.weights by decide +kernel]
        exact R2564.endpoints_ok) (sorted_of_strict _ R2564.strict)

theorem row2565 : RowHistogram (V2K14MovingAffine20.part0[5]) := by
  let r := V2K14MovingAffine20.part0[5]
  let s := MidSpectra.shape81
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2565.groups R2565.strict
  · rw [show r.sourceIndex = 2609 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2565.tape R2565.word (explicit_masks _) R2565.groups
      R2565.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2565.weights by decide +kernel]
        exact R2565.endpoints_ok) (sorted_of_strict _ R2565.strict)

theorem row2566 : RowHistogram (V2K14MovingAffine20.part0[6]) := by
  let r := V2K14MovingAffine20.part0[6]
  let s := (LargeSpectra.data60.complete LargeSpectra.valid60 LargeSpectra.unique60)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2566.groups R2566.strict
  · rw [show r.sourceIndex = 2610 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2566.tape R2566.word (canonical_masks LargeSpectra.data60 LargeSpectra.valid60 LargeSpectra.unique60 LargeSpectra.Tape060.bits LargeSpectra.Tape060.valid) R2566.groups
      R2566.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2566.weights by decide +kernel]
        exact R2566.endpoints_ok) (sorted_of_strict _ R2566.strict)

theorem row2567 : RowHistogram (V2K14MovingAffine20.part0[7]) := by
  let r := V2K14MovingAffine20.part0[7]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2567.groups R2567.strict
  · rw [show r.sourceIndex = 2611 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2567.tape R2567.word (explicit_masks _) R2567.groups
      R2567.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2567.weights by decide +kernel]
        exact R2567.endpoints_ok) (sorted_of_strict _ R2567.strict)

theorem V2K14GroupRows320_covered : ∀ r ∈ V2K14MovingAffine20.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2560
  · exact row2561
  · exact row2562
  · exact row2563
  · exact row2564
  · exact row2565
  · exact row2566
  · exact row2567

end DistinctCycleLengths.V2K14Moving.GroupChecks
