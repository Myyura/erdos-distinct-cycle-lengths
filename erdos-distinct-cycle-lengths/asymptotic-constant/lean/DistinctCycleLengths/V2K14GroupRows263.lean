module
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2104
public import DistinctCycleLengths.V2K14LargeTape146
public import DistinctCycleLengths.V2K14GroupEvidence2105
public import DistinctCycleLengths.V2K14GroupEvidence2106
public import DistinctCycleLengths.V2K14GroupEvidence2107
public import DistinctCycleLengths.V2K14LargeTape193
public import DistinctCycleLengths.V2K14GroupEvidence2108
public import DistinctCycleLengths.V2K14GroupEvidence2109
public import DistinctCycleLengths.V2K14GroupEvidence2110
public import DistinctCycleLengths.V2K14GroupEvidence2111

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2104 : RowHistogram (V2K14MovingAffine16.part7[0]) := by
  let r := V2K14MovingAffine16.part7[0]
  let s := (LargeSpectra.data146.complete LargeSpectra.valid146 LargeSpectra.unique146)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2104.groups R2104.strict
  · rw [show r.sourceIndex = 2148 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2104.tape R2104.word (canonical_masks LargeSpectra.data146 LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid) R2104.groups
      R2104.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2104.weights by decide +kernel]
        exact R2104.endpoints_ok) (sorted_of_strict _ R2104.strict)

theorem row2105 : RowHistogram (V2K14MovingAffine16.part7[1]) := by
  let r := V2K14MovingAffine16.part7[1]
  let s := (LargeSpectra.data146.complete LargeSpectra.valid146 LargeSpectra.unique146)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2105.groups R2105.strict
  · rw [show r.sourceIndex = 2149 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2105.tape R2105.word (canonical_masks LargeSpectra.data146 LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid) R2105.groups
      R2105.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2105.weights by decide +kernel]
        exact R2105.endpoints_ok) (sorted_of_strict _ R2105.strict)

theorem row2106 : RowHistogram (V2K14MovingAffine16.part7[2]) := by
  let r := V2K14MovingAffine16.part7[2]
  let s := (LargeSpectra.data146.complete LargeSpectra.valid146 LargeSpectra.unique146)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2106.groups R2106.strict
  · rw [show r.sourceIndex = 2150 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2106.tape R2106.word (canonical_masks LargeSpectra.data146 LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid) R2106.groups
      R2106.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2106.weights by decide +kernel]
        exact R2106.endpoints_ok) (sorted_of_strict _ R2106.strict)

theorem row2107 : RowHistogram (V2K14MovingAffine16.part7[3]) := by
  let r := V2K14MovingAffine16.part7[3]
  let s := (LargeSpectra.data193.complete LargeSpectra.valid193 LargeSpectra.unique193)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2107.groups R2107.strict
  · rw [show r.sourceIndex = 2151 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2107.tape R2107.word (canonical_masks LargeSpectra.data193 LargeSpectra.valid193 LargeSpectra.unique193 LargeSpectra.Tape193.bits LargeSpectra.Tape193.valid) R2107.groups
      R2107.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2107.weights by decide +kernel]
        exact R2107.endpoints_ok) (sorted_of_strict _ R2107.strict)

theorem row2108 : RowHistogram (V2K14MovingAffine16.part7[4]) := by
  let r := V2K14MovingAffine16.part7[4]
  let s := (LargeSpectra.data193.complete LargeSpectra.valid193 LargeSpectra.unique193)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2108.groups R2108.strict
  · rw [show r.sourceIndex = 2152 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2108.tape R2108.word (canonical_masks LargeSpectra.data193 LargeSpectra.valid193 LargeSpectra.unique193 LargeSpectra.Tape193.bits LargeSpectra.Tape193.valid) R2108.groups
      R2108.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2108.weights by decide +kernel]
        exact R2108.endpoints_ok) (sorted_of_strict _ R2108.strict)

theorem row2109 : RowHistogram (V2K14MovingAffine16.part7[5]) := by
  let r := V2K14MovingAffine16.part7[5]
  let s := (LargeSpectra.data193.complete LargeSpectra.valid193 LargeSpectra.unique193)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2109.groups R2109.strict
  · rw [show r.sourceIndex = 2153 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2109.tape R2109.word (canonical_masks LargeSpectra.data193 LargeSpectra.valid193 LargeSpectra.unique193 LargeSpectra.Tape193.bits LargeSpectra.Tape193.valid) R2109.groups
      R2109.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2109.weights by decide +kernel]
        exact R2109.endpoints_ok) (sorted_of_strict _ R2109.strict)

theorem row2110 : RowHistogram (V2K14MovingAffine16.part7[6]) := by
  let r := V2K14MovingAffine16.part7[6]
  let s := (LargeSpectra.data193.complete LargeSpectra.valid193 LargeSpectra.unique193)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2110.groups R2110.strict
  · rw [show r.sourceIndex = 2154 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2110.tape R2110.word (canonical_masks LargeSpectra.data193 LargeSpectra.valid193 LargeSpectra.unique193 LargeSpectra.Tape193.bits LargeSpectra.Tape193.valid) R2110.groups
      R2110.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2110.weights by decide +kernel]
        exact R2110.endpoints_ok) (sorted_of_strict _ R2110.strict)

theorem row2111 : RowHistogram (V2K14MovingAffine16.part7[7]) := by
  let r := V2K14MovingAffine16.part7[7]
  let s := (LargeSpectra.data193.complete LargeSpectra.valid193 LargeSpectra.unique193)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2111.groups R2111.strict
  · rw [show r.sourceIndex = 2155 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2111.tape R2111.word (canonical_masks LargeSpectra.data193 LargeSpectra.valid193 LargeSpectra.unique193 LargeSpectra.Tape193.bits LargeSpectra.Tape193.valid) R2111.groups
      R2111.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2111.weights by decide +kernel]
        exact R2111.endpoints_ok) (sorted_of_strict _ R2111.strict)

theorem V2K14GroupRows263_covered : ∀ r ∈ V2K14MovingAffine16.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2104
  · exact row2105
  · exact row2106
  · exact row2107
  · exact row2108
  · exact row2109
  · exact row2110
  · exact row2111

end DistinctCycleLengths.V2K14Moving.GroupChecks
