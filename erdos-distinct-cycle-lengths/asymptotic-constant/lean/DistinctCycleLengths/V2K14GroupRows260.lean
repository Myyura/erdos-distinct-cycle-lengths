module
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2080
public import DistinctCycleLengths.V2K14LargeTape028
public import DistinctCycleLengths.V2K14GroupEvidence2081
public import DistinctCycleLengths.V2K14LargeTape004
public import DistinctCycleLengths.V2K14GroupEvidence2082
public import DistinctCycleLengths.V2K14GroupEvidence2083
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence2084
public import DistinctCycleLengths.V2K14LargeTape278
public import DistinctCycleLengths.V2K14GroupEvidence2085
public import DistinctCycleLengths.V2K14GroupEvidence2086
public import DistinctCycleLengths.V2K14GroupEvidence2087
public import DistinctCycleLengths.V2K14LargeTape066

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2080 : RowHistogram (V2K14MovingAffine16.part4[0]) := by
  let r := V2K14MovingAffine16.part4[0]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2080.groups R2080.strict
  · rw [show r.sourceIndex = 2124 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2080.tape R2080.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R2080.groups
      R2080.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2080.weights by decide +kernel]
        exact R2080.endpoints_ok) (sorted_of_strict _ R2080.strict)

theorem row2081 : RowHistogram (V2K14MovingAffine16.part4[1]) := by
  let r := V2K14MovingAffine16.part4[1]
  let s := (LargeSpectra.data4.complete LargeSpectra.valid4 LargeSpectra.unique4)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2081.groups R2081.strict
  · rw [show r.sourceIndex = 2125 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2081.tape R2081.word (canonical_masks LargeSpectra.data4 LargeSpectra.valid4 LargeSpectra.unique4 LargeSpectra.Tape004.bits LargeSpectra.Tape004.valid) R2081.groups
      R2081.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2081.weights by decide +kernel]
        exact R2081.endpoints_ok) (sorted_of_strict _ R2081.strict)

theorem row2082 : RowHistogram (V2K14MovingAffine16.part4[2]) := by
  let r := V2K14MovingAffine16.part4[2]
  let s := (LargeSpectra.data4.complete LargeSpectra.valid4 LargeSpectra.unique4)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2082.groups R2082.strict
  · rw [show r.sourceIndex = 2126 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2082.tape R2082.word (canonical_masks LargeSpectra.data4 LargeSpectra.valid4 LargeSpectra.unique4 LargeSpectra.Tape004.bits LargeSpectra.Tape004.valid) R2082.groups
      R2082.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2082.weights by decide +kernel]
        exact R2082.endpoints_ok) (sorted_of_strict _ R2082.strict)

theorem row2083 : RowHistogram (V2K14MovingAffine16.part4[3]) := by
  let r := V2K14MovingAffine16.part4[3]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2083.groups R2083.strict
  · rw [show r.sourceIndex = 2127 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2083.tape R2083.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2083.groups
      R2083.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2083.weights by decide +kernel]
        exact R2083.endpoints_ok) (sorted_of_strict _ R2083.strict)

theorem row2084 : RowHistogram (V2K14MovingAffine16.part4[4]) := by
  let r := V2K14MovingAffine16.part4[4]
  let s := (LargeSpectra.data278.complete LargeSpectra.valid278 LargeSpectra.unique278)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2084.groups R2084.strict
  · rw [show r.sourceIndex = 2128 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2084.tape R2084.word (canonical_masks LargeSpectra.data278 LargeSpectra.valid278 LargeSpectra.unique278 LargeSpectra.Tape278.bits LargeSpectra.Tape278.valid) R2084.groups
      R2084.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2084.weights by decide +kernel]
        exact R2084.endpoints_ok) (sorted_of_strict _ R2084.strict)

theorem row2085 : RowHistogram (V2K14MovingAffine16.part4[5]) := by
  let r := V2K14MovingAffine16.part4[5]
  let s := (LargeSpectra.data278.complete LargeSpectra.valid278 LargeSpectra.unique278)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2085.groups R2085.strict
  · rw [show r.sourceIndex = 2129 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2085.tape R2085.word (canonical_masks LargeSpectra.data278 LargeSpectra.valid278 LargeSpectra.unique278 LargeSpectra.Tape278.bits LargeSpectra.Tape278.valid) R2085.groups
      R2085.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2085.weights by decide +kernel]
        exact R2085.endpoints_ok) (sorted_of_strict _ R2085.strict)

theorem row2086 : RowHistogram (V2K14MovingAffine16.part4[6]) := by
  let r := V2K14MovingAffine16.part4[6]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2086.groups R2086.strict
  · rw [show r.sourceIndex = 2130 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2086.tape R2086.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R2086.groups
      R2086.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2086.weights by decide +kernel]
        exact R2086.endpoints_ok) (sorted_of_strict _ R2086.strict)

theorem row2087 : RowHistogram (V2K14MovingAffine16.part4[7]) := by
  let r := V2K14MovingAffine16.part4[7]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2087.groups R2087.strict
  · rw [show r.sourceIndex = 2131 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2087.tape R2087.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2087.groups
      R2087.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2087.weights by decide +kernel]
        exact R2087.endpoints_ok) (sorted_of_strict _ R2087.strict)

theorem V2K14GroupRows260_covered : ∀ r ∈ V2K14MovingAffine16.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2080
  · exact row2081
  · exact row2082
  · exact row2083
  · exact row2084
  · exact row2085
  · exact row2086
  · exact row2087

end DistinctCycleLengths.V2K14Moving.GroupChecks
