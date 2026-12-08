module
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2112
public import DistinctCycleLengths.V2K14LargeTape193
public import DistinctCycleLengths.V2K14GroupEvidence2113
public import DistinctCycleLengths.V2K14GroupEvidence2114
public import DistinctCycleLengths.V2K14GroupEvidence2115
public import DistinctCycleLengths.V2K14LargeTape202
public import DistinctCycleLengths.V2K14GroupEvidence2116
public import DistinctCycleLengths.V2K14LargeTape124
public import DistinctCycleLengths.V2K14GroupEvidence2117
public import DistinctCycleLengths.V2K14LargeTape022
public import DistinctCycleLengths.V2K14GroupEvidence2118
public import DistinctCycleLengths.V2K14LargeTape146
public import DistinctCycleLengths.V2K14GroupEvidence2119

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2112 : RowHistogram (V2K14MovingAffine16.part8[0]) := by
  let r := V2K14MovingAffine16.part8[0]
  let s := (LargeSpectra.data193.complete LargeSpectra.valid193 LargeSpectra.unique193)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2112.groups R2112.strict
  · rw [show r.sourceIndex = 2156 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2112.tape R2112.word (canonical_masks LargeSpectra.data193 LargeSpectra.valid193 LargeSpectra.unique193 LargeSpectra.Tape193.bits LargeSpectra.Tape193.valid) R2112.groups
      R2112.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2112.weights by decide +kernel]
        exact R2112.endpoints_ok) (sorted_of_strict _ R2112.strict)

theorem row2113 : RowHistogram (V2K14MovingAffine16.part8[1]) := by
  let r := V2K14MovingAffine16.part8[1]
  let s := (LargeSpectra.data193.complete LargeSpectra.valid193 LargeSpectra.unique193)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2113.groups R2113.strict
  · rw [show r.sourceIndex = 2157 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2113.tape R2113.word (canonical_masks LargeSpectra.data193 LargeSpectra.valid193 LargeSpectra.unique193 LargeSpectra.Tape193.bits LargeSpectra.Tape193.valid) R2113.groups
      R2113.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2113.weights by decide +kernel]
        exact R2113.endpoints_ok) (sorted_of_strict _ R2113.strict)

theorem row2114 : RowHistogram (V2K14MovingAffine16.part8[2]) := by
  let r := V2K14MovingAffine16.part8[2]
  let s := (LargeSpectra.data193.complete LargeSpectra.valid193 LargeSpectra.unique193)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2114.groups R2114.strict
  · rw [show r.sourceIndex = 2158 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2114.tape R2114.word (canonical_masks LargeSpectra.data193 LargeSpectra.valid193 LargeSpectra.unique193 LargeSpectra.Tape193.bits LargeSpectra.Tape193.valid) R2114.groups
      R2114.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2114.weights by decide +kernel]
        exact R2114.endpoints_ok) (sorted_of_strict _ R2114.strict)

theorem row2115 : RowHistogram (V2K14MovingAffine16.part8[3]) := by
  let r := V2K14MovingAffine16.part8[3]
  let s := (LargeSpectra.data202.complete LargeSpectra.valid202 LargeSpectra.unique202)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2115.groups R2115.strict
  · rw [show r.sourceIndex = 2159 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2115.tape R2115.word (canonical_masks LargeSpectra.data202 LargeSpectra.valid202 LargeSpectra.unique202 LargeSpectra.Tape202.bits LargeSpectra.Tape202.valid) R2115.groups
      R2115.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2115.weights by decide +kernel]
        exact R2115.endpoints_ok) (sorted_of_strict _ R2115.strict)

theorem row2116 : RowHistogram (V2K14MovingAffine16.part8[4]) := by
  let r := V2K14MovingAffine16.part8[4]
  let s := (LargeSpectra.data124.complete LargeSpectra.valid124 LargeSpectra.unique124)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2116.groups R2116.strict
  · rw [show r.sourceIndex = 2160 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2116.tape R2116.word (canonical_masks LargeSpectra.data124 LargeSpectra.valid124 LargeSpectra.unique124 LargeSpectra.Tape124.bits LargeSpectra.Tape124.valid) R2116.groups
      R2116.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2116.weights by decide +kernel]
        exact R2116.endpoints_ok) (sorted_of_strict _ R2116.strict)

theorem row2117 : RowHistogram (V2K14MovingAffine16.part8[5]) := by
  let r := V2K14MovingAffine16.part8[5]
  let s := (LargeSpectra.data22.complete LargeSpectra.valid22 LargeSpectra.unique22)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2117.groups R2117.strict
  · rw [show r.sourceIndex = 2161 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2117.tape R2117.word (canonical_masks LargeSpectra.data22 LargeSpectra.valid22 LargeSpectra.unique22 LargeSpectra.Tape022.bits LargeSpectra.Tape022.valid) R2117.groups
      R2117.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2117.weights by decide +kernel]
        exact R2117.endpoints_ok) (sorted_of_strict _ R2117.strict)

theorem row2118 : RowHistogram (V2K14MovingAffine16.part8[6]) := by
  let r := V2K14MovingAffine16.part8[6]
  let s := (LargeSpectra.data146.complete LargeSpectra.valid146 LargeSpectra.unique146)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2118.groups R2118.strict
  · rw [show r.sourceIndex = 2162 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2118.tape R2118.word (canonical_masks LargeSpectra.data146 LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid) R2118.groups
      R2118.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2118.weights by decide +kernel]
        exact R2118.endpoints_ok) (sorted_of_strict _ R2118.strict)

theorem row2119 : RowHistogram (V2K14MovingAffine16.part8[7]) := by
  let r := V2K14MovingAffine16.part8[7]
  let s := (LargeSpectra.data146.complete LargeSpectra.valid146 LargeSpectra.unique146)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2119.groups R2119.strict
  · rw [show r.sourceIndex = 2163 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2119.tape R2119.word (canonical_masks LargeSpectra.data146 LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid) R2119.groups
      R2119.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2119.weights by decide +kernel]
        exact R2119.endpoints_ok) (sorted_of_strict _ R2119.strict)

theorem V2K14GroupRows264_covered : ∀ r ∈ V2K14MovingAffine16.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2112
  · exact row2113
  · exact row2114
  · exact row2115
  · exact row2116
  · exact row2117
  · exact row2118
  · exact row2119

end DistinctCycleLengths.V2K14Moving.GroupChecks
