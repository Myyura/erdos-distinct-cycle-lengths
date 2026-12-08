module
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2168
public import DistinctCycleLengths.V2K14MidShape061
public import DistinctCycleLengths.V2K14GroupEvidence2169
public import DistinctCycleLengths.V2K14GroupEvidence2170
public import DistinctCycleLengths.V2K14GroupEvidence2171
public import DistinctCycleLengths.V2K14GroupEvidence2172
public import DistinctCycleLengths.V2K14GroupEvidence2173
public import DistinctCycleLengths.V2K14GroupEvidence2174
public import DistinctCycleLengths.V2K14LargeTape114
public import DistinctCycleLengths.V2K14GroupEvidence2175
public import DistinctCycleLengths.V2K14MidShape005

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2168 : RowHistogram (V2K14MovingAffine16.part15[0]) := by
  let r := V2K14MovingAffine16.part15[0]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2168.groups R2168.strict
  · rw [show r.sourceIndex = 2212 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2168.tape R2168.word (explicit_masks _) R2168.groups
      R2168.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2168.weights by decide +kernel]
        exact R2168.endpoints_ok) (sorted_of_strict _ R2168.strict)

theorem row2169 : RowHistogram (V2K14MovingAffine16.part15[1]) := by
  let r := V2K14MovingAffine16.part15[1]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2169.groups R2169.strict
  · rw [show r.sourceIndex = 2213 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2169.tape R2169.word (explicit_masks _) R2169.groups
      R2169.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2169.weights by decide +kernel]
        exact R2169.endpoints_ok) (sorted_of_strict _ R2169.strict)

theorem row2170 : RowHistogram (V2K14MovingAffine16.part15[2]) := by
  let r := V2K14MovingAffine16.part15[2]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2170.groups R2170.strict
  · rw [show r.sourceIndex = 2214 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2170.tape R2170.word (explicit_masks _) R2170.groups
      R2170.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2170.weights by decide +kernel]
        exact R2170.endpoints_ok) (sorted_of_strict _ R2170.strict)

theorem row2171 : RowHistogram (V2K14MovingAffine16.part15[3]) := by
  let r := V2K14MovingAffine16.part15[3]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2171.groups R2171.strict
  · rw [show r.sourceIndex = 2215 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2171.tape R2171.word (explicit_masks _) R2171.groups
      R2171.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2171.weights by decide +kernel]
        exact R2171.endpoints_ok) (sorted_of_strict _ R2171.strict)

theorem row2172 : RowHistogram (V2K14MovingAffine16.part15[4]) := by
  let r := V2K14MovingAffine16.part15[4]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2172.groups R2172.strict
  · rw [show r.sourceIndex = 2216 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2172.tape R2172.word (explicit_masks _) R2172.groups
      R2172.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2172.weights by decide +kernel]
        exact R2172.endpoints_ok) (sorted_of_strict _ R2172.strict)

theorem row2173 : RowHistogram (V2K14MovingAffine16.part15[5]) := by
  let r := V2K14MovingAffine16.part15[5]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2173.groups R2173.strict
  · rw [show r.sourceIndex = 2217 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2173.tape R2173.word (explicit_masks _) R2173.groups
      R2173.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2173.weights by decide +kernel]
        exact R2173.endpoints_ok) (sorted_of_strict _ R2173.strict)

theorem row2174 : RowHistogram (V2K14MovingAffine16.part15[6]) := by
  let r := V2K14MovingAffine16.part15[6]
  let s := (LargeSpectra.data114.complete LargeSpectra.valid114 LargeSpectra.unique114)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2174.groups R2174.strict
  · rw [show r.sourceIndex = 2218 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2174.tape R2174.word (canonical_masks LargeSpectra.data114 LargeSpectra.valid114 LargeSpectra.unique114 LargeSpectra.Tape114.bits LargeSpectra.Tape114.valid) R2174.groups
      R2174.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2174.weights by decide +kernel]
        exact R2174.endpoints_ok) (sorted_of_strict _ R2174.strict)

theorem row2175 : RowHistogram (V2K14MovingAffine16.part15[7]) := by
  let r := V2K14MovingAffine16.part15[7]
  let s := MidSpectra.shape5
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2175.groups R2175.strict
  · rw [show r.sourceIndex = 2219 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2175.tape R2175.word (explicit_masks _) R2175.groups
      R2175.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2175.weights by decide +kernel]
        exact R2175.endpoints_ok) (sorted_of_strict _ R2175.strict)

theorem V2K14GroupRows271_covered : ∀ r ∈ V2K14MovingAffine16.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2168
  · exact row2169
  · exact row2170
  · exact row2171
  · exact row2172
  · exact row2173
  · exact row2174
  · exact row2175

end DistinctCycleLengths.V2K14Moving.GroupChecks
