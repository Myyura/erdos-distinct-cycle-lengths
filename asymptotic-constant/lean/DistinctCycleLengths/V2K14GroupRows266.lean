module
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2128
public import DistinctCycleLengths.V2K14LargeTape277
public import DistinctCycleLengths.V2K14GroupEvidence2129
public import DistinctCycleLengths.V2K14LargeTape253
public import DistinctCycleLengths.V2K14GroupEvidence2130
public import DistinctCycleLengths.V2K14LargeTape296
public import DistinctCycleLengths.V2K14GroupEvidence2131
public import DistinctCycleLengths.V2K14LargeTape058
public import DistinctCycleLengths.V2K14GroupEvidence2132
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence2133
public import DistinctCycleLengths.V2K14LargeTape114
public import DistinctCycleLengths.V2K14GroupEvidence2134
public import DistinctCycleLengths.V2K14GroupEvidence2135
public import DistinctCycleLengths.V2K14MidShape003

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2128 : RowHistogram (V2K14MovingAffine16.part10[0]) := by
  let r := V2K14MovingAffine16.part10[0]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2128.groups R2128.strict
  · rw [show r.sourceIndex = 2172 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2128.tape R2128.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R2128.groups
      R2128.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2128.weights by decide +kernel]
        exact R2128.endpoints_ok) (sorted_of_strict _ R2128.strict)

theorem row2129 : RowHistogram (V2K14MovingAffine16.part10[1]) := by
  let r := V2K14MovingAffine16.part10[1]
  let s := (LargeSpectra.data253.complete LargeSpectra.valid253 LargeSpectra.unique253)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2129.groups R2129.strict
  · rw [show r.sourceIndex = 2173 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2129.tape R2129.word (canonical_masks LargeSpectra.data253 LargeSpectra.valid253 LargeSpectra.unique253 LargeSpectra.Tape253.bits LargeSpectra.Tape253.valid) R2129.groups
      R2129.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2129.weights by decide +kernel]
        exact R2129.endpoints_ok) (sorted_of_strict _ R2129.strict)

theorem row2130 : RowHistogram (V2K14MovingAffine16.part10[2]) := by
  let r := V2K14MovingAffine16.part10[2]
  let s := (LargeSpectra.data296.complete LargeSpectra.valid296 LargeSpectra.unique296)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2130.groups R2130.strict
  · rw [show r.sourceIndex = 2174 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2130.tape R2130.word (canonical_masks LargeSpectra.data296 LargeSpectra.valid296 LargeSpectra.unique296 LargeSpectra.Tape296.bits LargeSpectra.Tape296.valid) R2130.groups
      R2130.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2130.weights by decide +kernel]
        exact R2130.endpoints_ok) (sorted_of_strict _ R2130.strict)

theorem row2131 : RowHistogram (V2K14MovingAffine16.part10[3]) := by
  let r := V2K14MovingAffine16.part10[3]
  let s := (LargeSpectra.data58.complete LargeSpectra.valid58 LargeSpectra.unique58)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2131.groups R2131.strict
  · rw [show r.sourceIndex = 2175 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2131.tape R2131.word (canonical_masks LargeSpectra.data58 LargeSpectra.valid58 LargeSpectra.unique58 LargeSpectra.Tape058.bits LargeSpectra.Tape058.valid) R2131.groups
      R2131.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2131.weights by decide +kernel]
        exact R2131.endpoints_ok) (sorted_of_strict _ R2131.strict)

theorem row2132 : RowHistogram (V2K14MovingAffine16.part10[4]) := by
  let r := V2K14MovingAffine16.part10[4]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2132.groups R2132.strict
  · rw [show r.sourceIndex = 2176 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2132.tape R2132.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2132.groups
      R2132.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2132.weights by decide +kernel]
        exact R2132.endpoints_ok) (sorted_of_strict _ R2132.strict)

theorem row2133 : RowHistogram (V2K14MovingAffine16.part10[5]) := by
  let r := V2K14MovingAffine16.part10[5]
  let s := (LargeSpectra.data114.complete LargeSpectra.valid114 LargeSpectra.unique114)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2133.groups R2133.strict
  · rw [show r.sourceIndex = 2177 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2133.tape R2133.word (canonical_masks LargeSpectra.data114 LargeSpectra.valid114 LargeSpectra.unique114 LargeSpectra.Tape114.bits LargeSpectra.Tape114.valid) R2133.groups
      R2133.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2133.weights by decide +kernel]
        exact R2133.endpoints_ok) (sorted_of_strict _ R2133.strict)

theorem row2134 : RowHistogram (V2K14MovingAffine16.part10[6]) := by
  let r := V2K14MovingAffine16.part10[6]
  let s := (LargeSpectra.data114.complete LargeSpectra.valid114 LargeSpectra.unique114)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2134.groups R2134.strict
  · rw [show r.sourceIndex = 2178 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2134.tape R2134.word (canonical_masks LargeSpectra.data114 LargeSpectra.valid114 LargeSpectra.unique114 LargeSpectra.Tape114.bits LargeSpectra.Tape114.valid) R2134.groups
      R2134.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2134.weights by decide +kernel]
        exact R2134.endpoints_ok) (sorted_of_strict _ R2134.strict)

theorem row2135 : RowHistogram (V2K14MovingAffine16.part10[7]) := by
  let r := V2K14MovingAffine16.part10[7]
  let s := MidSpectra.shape3
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2135.groups R2135.strict
  · rw [show r.sourceIndex = 2179 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2135.tape R2135.word (explicit_masks _) R2135.groups
      R2135.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2135.weights by decide +kernel]
        exact R2135.endpoints_ok) (sorted_of_strict _ R2135.strict)

theorem V2K14GroupRows266_covered : ∀ r ∈ V2K14MovingAffine16.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2128
  · exact row2129
  · exact row2130
  · exact row2131
  · exact row2132
  · exact row2133
  · exact row2134
  · exact row2135

end DistinctCycleLengths.V2K14Moving.GroupChecks
