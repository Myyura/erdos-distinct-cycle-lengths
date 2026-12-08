module
public import DistinctCycleLengths.V2K14MovingAffine15
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2040
public import DistinctCycleLengths.V2K14LargeTape224
public import DistinctCycleLengths.V2K14GroupEvidence2041
public import DistinctCycleLengths.V2K14GroupEvidence2042
public import DistinctCycleLengths.V2K14GroupEvidence2043
public import DistinctCycleLengths.V2K14GroupEvidence2044
public import DistinctCycleLengths.V2K14LargeTape215
public import DistinctCycleLengths.V2K14GroupEvidence2045
public import DistinctCycleLengths.V2K14GroupEvidence2046
public import DistinctCycleLengths.V2K14LargeTape004
public import DistinctCycleLengths.V2K14GroupEvidence2047

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2040 : RowHistogram (V2K14MovingAffine15.part15[0]) := by
  let r := V2K14MovingAffine15.part15[0]
  let s := (LargeSpectra.data224.complete LargeSpectra.valid224 LargeSpectra.unique224)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2040.groups R2040.strict
  · rw [show r.sourceIndex = 2084 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2040.tape R2040.word (canonical_masks LargeSpectra.data224 LargeSpectra.valid224 LargeSpectra.unique224 LargeSpectra.Tape224.bits LargeSpectra.Tape224.valid) R2040.groups
      R2040.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2040.weights by decide +kernel]
        exact R2040.endpoints_ok) (sorted_of_strict _ R2040.strict)

theorem row2041 : RowHistogram (V2K14MovingAffine15.part15[1]) := by
  let r := V2K14MovingAffine15.part15[1]
  let s := (LargeSpectra.data224.complete LargeSpectra.valid224 LargeSpectra.unique224)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2041.groups R2041.strict
  · rw [show r.sourceIndex = 2085 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2041.tape R2041.word (canonical_masks LargeSpectra.data224 LargeSpectra.valid224 LargeSpectra.unique224 LargeSpectra.Tape224.bits LargeSpectra.Tape224.valid) R2041.groups
      R2041.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2041.weights by decide +kernel]
        exact R2041.endpoints_ok) (sorted_of_strict _ R2041.strict)

theorem row2042 : RowHistogram (V2K14MovingAffine15.part15[2]) := by
  let r := V2K14MovingAffine15.part15[2]
  let s := (LargeSpectra.data224.complete LargeSpectra.valid224 LargeSpectra.unique224)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2042.groups R2042.strict
  · rw [show r.sourceIndex = 2086 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2042.tape R2042.word (canonical_masks LargeSpectra.data224 LargeSpectra.valid224 LargeSpectra.unique224 LargeSpectra.Tape224.bits LargeSpectra.Tape224.valid) R2042.groups
      R2042.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2042.weights by decide +kernel]
        exact R2042.endpoints_ok) (sorted_of_strict _ R2042.strict)

theorem row2043 : RowHistogram (V2K14MovingAffine15.part15[3]) := by
  let r := V2K14MovingAffine15.part15[3]
  let s := (LargeSpectra.data224.complete LargeSpectra.valid224 LargeSpectra.unique224)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2043.groups R2043.strict
  · rw [show r.sourceIndex = 2087 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2043.tape R2043.word (canonical_masks LargeSpectra.data224 LargeSpectra.valid224 LargeSpectra.unique224 LargeSpectra.Tape224.bits LargeSpectra.Tape224.valid) R2043.groups
      R2043.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2043.weights by decide +kernel]
        exact R2043.endpoints_ok) (sorted_of_strict _ R2043.strict)

theorem row2044 : RowHistogram (V2K14MovingAffine15.part15[4]) := by
  let r := V2K14MovingAffine15.part15[4]
  let s := (LargeSpectra.data215.complete LargeSpectra.valid215 LargeSpectra.unique215)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2044.groups R2044.strict
  · rw [show r.sourceIndex = 2088 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2044.tape R2044.word (canonical_masks LargeSpectra.data215 LargeSpectra.valid215 LargeSpectra.unique215 LargeSpectra.Tape215.bits LargeSpectra.Tape215.valid) R2044.groups
      R2044.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2044.weights by decide +kernel]
        exact R2044.endpoints_ok) (sorted_of_strict _ R2044.strict)

theorem row2045 : RowHistogram (V2K14MovingAffine15.part15[5]) := by
  let r := V2K14MovingAffine15.part15[5]
  let s := (LargeSpectra.data215.complete LargeSpectra.valid215 LargeSpectra.unique215)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2045.groups R2045.strict
  · rw [show r.sourceIndex = 2089 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2045.tape R2045.word (canonical_masks LargeSpectra.data215 LargeSpectra.valid215 LargeSpectra.unique215 LargeSpectra.Tape215.bits LargeSpectra.Tape215.valid) R2045.groups
      R2045.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2045.weights by decide +kernel]
        exact R2045.endpoints_ok) (sorted_of_strict _ R2045.strict)

theorem row2046 : RowHistogram (V2K14MovingAffine15.part15[6]) := by
  let r := V2K14MovingAffine15.part15[6]
  let s := (LargeSpectra.data4.complete LargeSpectra.valid4 LargeSpectra.unique4)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2046.groups R2046.strict
  · rw [show r.sourceIndex = 2090 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2046.tape R2046.word (canonical_masks LargeSpectra.data4 LargeSpectra.valid4 LargeSpectra.unique4 LargeSpectra.Tape004.bits LargeSpectra.Tape004.valid) R2046.groups
      R2046.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2046.weights by decide +kernel]
        exact R2046.endpoints_ok) (sorted_of_strict _ R2046.strict)

theorem row2047 : RowHistogram (V2K14MovingAffine15.part15[7]) := by
  let r := V2K14MovingAffine15.part15[7]
  let s := (LargeSpectra.data4.complete LargeSpectra.valid4 LargeSpectra.unique4)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2047.groups R2047.strict
  · rw [show r.sourceIndex = 2091 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2047.tape R2047.word (canonical_masks LargeSpectra.data4 LargeSpectra.valid4 LargeSpectra.unique4 LargeSpectra.Tape004.bits LargeSpectra.Tape004.valid) R2047.groups
      R2047.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2047.weights by decide +kernel]
        exact R2047.endpoints_ok) (sorted_of_strict _ R2047.strict)

theorem V2K14GroupRows255_covered : ∀ r ∈ V2K14MovingAffine15.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2040
  · exact row2041
  · exact row2042
  · exact row2043
  · exact row2044
  · exact row2045
  · exact row2046
  · exact row2047

end DistinctCycleLengths.V2K14Moving.GroupChecks
