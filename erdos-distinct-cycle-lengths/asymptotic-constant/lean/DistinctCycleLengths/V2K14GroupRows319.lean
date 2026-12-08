module
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2552
public import DistinctCycleLengths.V2K14LargeTape112
public import DistinctCycleLengths.V2K14GroupEvidence2553
public import DistinctCycleLengths.V2K14LargeTape063
public import DistinctCycleLengths.V2K14GroupEvidence2554
public import DistinctCycleLengths.V2K14MidShape024
public import DistinctCycleLengths.V2K14GroupEvidence2555
public import DistinctCycleLengths.V2K14LargeTape038
public import DistinctCycleLengths.V2K14GroupEvidence2556
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14GroupEvidence2557
public import DistinctCycleLengths.V2K14LargeTape040
public import DistinctCycleLengths.V2K14GroupEvidence2558
public import DistinctCycleLengths.V2K14MidShape128
public import DistinctCycleLengths.V2K14GroupEvidence2559
public import DistinctCycleLengths.V2K14MidShape061

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2552 : RowHistogram (V2K14MovingAffine19.part15[0]) := by
  let r := V2K14MovingAffine19.part15[0]
  let s := (LargeSpectra.data112.complete LargeSpectra.valid112 LargeSpectra.unique112)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2552.groups R2552.strict
  · rw [show r.sourceIndex = 2596 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2552.tape R2552.word (canonical_masks LargeSpectra.data112 LargeSpectra.valid112 LargeSpectra.unique112 LargeSpectra.Tape112.bits LargeSpectra.Tape112.valid) R2552.groups
      R2552.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2552.weights by decide +kernel]
        exact R2552.endpoints_ok) (sorted_of_strict _ R2552.strict)

theorem row2553 : RowHistogram (V2K14MovingAffine19.part15[1]) := by
  let r := V2K14MovingAffine19.part15[1]
  let s := (LargeSpectra.data63.complete LargeSpectra.valid63 LargeSpectra.unique63)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2553.groups R2553.strict
  · rw [show r.sourceIndex = 2597 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2553.tape R2553.word (canonical_masks LargeSpectra.data63 LargeSpectra.valid63 LargeSpectra.unique63 LargeSpectra.Tape063.bits LargeSpectra.Tape063.valid) R2553.groups
      R2553.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2553.weights by decide +kernel]
        exact R2553.endpoints_ok) (sorted_of_strict _ R2553.strict)

theorem row2554 : RowHistogram (V2K14MovingAffine19.part15[2]) := by
  let r := V2K14MovingAffine19.part15[2]
  let s := MidSpectra.shape24
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2554.groups R2554.strict
  · rw [show r.sourceIndex = 2598 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 95 R2554.tape R2554.word (explicit_masks _) R2554.groups
      R2554.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2554.weights by decide +kernel]
        exact R2554.endpoints_ok) (sorted_of_strict _ R2554.strict)

theorem row2555 : RowHistogram (V2K14MovingAffine19.part15[3]) := by
  let r := V2K14MovingAffine19.part15[3]
  let s := (LargeSpectra.data38.complete LargeSpectra.valid38 LargeSpectra.unique38)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2555.groups R2555.strict
  · rw [show r.sourceIndex = 2599 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2555.tape R2555.word (canonical_masks LargeSpectra.data38 LargeSpectra.valid38 LargeSpectra.unique38 LargeSpectra.Tape038.bits LargeSpectra.Tape038.valid) R2555.groups
      R2555.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R2555.weights by decide +kernel]
        exact R2555.endpoints_ok) (sorted_of_strict _ R2555.strict)

theorem row2556 : RowHistogram (V2K14MovingAffine19.part15[4]) := by
  let r := V2K14MovingAffine19.part15[4]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2556.groups R2556.strict
  · rw [show r.sourceIndex = 2600 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R2556.tape R2556.word (explicit_masks _) R2556.groups
      R2556.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2556.weights by decide +kernel]
        exact R2556.endpoints_ok) (sorted_of_strict _ R2556.strict)

theorem row2557 : RowHistogram (V2K14MovingAffine19.part15[5]) := by
  let r := V2K14MovingAffine19.part15[5]
  let s := (LargeSpectra.data40.complete LargeSpectra.valid40 LargeSpectra.unique40)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2557.groups R2557.strict
  · rw [show r.sourceIndex = 2601 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2557.tape R2557.word (canonical_masks LargeSpectra.data40 LargeSpectra.valid40 LargeSpectra.unique40 LargeSpectra.Tape040.bits LargeSpectra.Tape040.valid) R2557.groups
      R2557.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2557.weights by decide +kernel]
        exact R2557.endpoints_ok) (sorted_of_strict _ R2557.strict)

theorem row2558 : RowHistogram (V2K14MovingAffine19.part15[6]) := by
  let r := V2K14MovingAffine19.part15[6]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2558.groups R2558.strict
  · rw [show r.sourceIndex = 2602 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2558.tape R2558.word (explicit_masks _) R2558.groups
      R2558.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2558.weights by decide +kernel]
        exact R2558.endpoints_ok) (sorted_of_strict _ R2558.strict)

theorem row2559 : RowHistogram (V2K14MovingAffine19.part15[7]) := by
  let r := V2K14MovingAffine19.part15[7]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2559.groups R2559.strict
  · rw [show r.sourceIndex = 2603 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2559.tape R2559.word (explicit_masks _) R2559.groups
      R2559.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2559.weights by decide +kernel]
        exact R2559.endpoints_ok) (sorted_of_strict _ R2559.strict)

theorem V2K14GroupRows319_covered : ∀ r ∈ V2K14MovingAffine19.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2552
  · exact row2553
  · exact row2554
  · exact row2555
  · exact row2556
  · exact row2557
  · exact row2558
  · exact row2559

end DistinctCycleLengths.V2K14Moving.GroupChecks
