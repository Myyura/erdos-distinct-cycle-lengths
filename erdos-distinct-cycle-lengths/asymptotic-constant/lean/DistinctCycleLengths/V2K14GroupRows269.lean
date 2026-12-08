module
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2152
public import DistinctCycleLengths.V2K14MidShape039
public import DistinctCycleLengths.V2K14GroupEvidence2153
public import DistinctCycleLengths.V2K14GroupEvidence2154
public import DistinctCycleLengths.V2K14LargeTape066
public import DistinctCycleLengths.V2K14GroupEvidence2155
public import DistinctCycleLengths.V2K14MidShape105
public import DistinctCycleLengths.V2K14GroupEvidence2156
public import DistinctCycleLengths.V2K14GroupEvidence2157
public import DistinctCycleLengths.V2K14MidShape085
public import DistinctCycleLengths.V2K14GroupEvidence2158
public import DistinctCycleLengths.V2K14GroupEvidence2159
public import DistinctCycleLengths.V2K14LargeTape146

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2152 : RowHistogram (V2K14MovingAffine16.part13[0]) := by
  let r := V2K14MovingAffine16.part13[0]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2152.groups R2152.strict
  · rw [show r.sourceIndex = 2196 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2152.tape R2152.word (explicit_masks _) R2152.groups
      R2152.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2152.weights by decide +kernel]
        exact R2152.endpoints_ok) (sorted_of_strict _ R2152.strict)

theorem row2153 : RowHistogram (V2K14MovingAffine16.part13[1]) := by
  let r := V2K14MovingAffine16.part13[1]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2153.groups R2153.strict
  · rw [show r.sourceIndex = 2197 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2153.tape R2153.word (explicit_masks _) R2153.groups
      R2153.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2153.weights by decide +kernel]
        exact R2153.endpoints_ok) (sorted_of_strict _ R2153.strict)

theorem row2154 : RowHistogram (V2K14MovingAffine16.part13[2]) := by
  let r := V2K14MovingAffine16.part13[2]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2154.groups R2154.strict
  · rw [show r.sourceIndex = 2198 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2154.tape R2154.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2154.groups
      R2154.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2154.weights by decide +kernel]
        exact R2154.endpoints_ok) (sorted_of_strict _ R2154.strict)

theorem row2155 : RowHistogram (V2K14MovingAffine16.part13[3]) := by
  let r := V2K14MovingAffine16.part13[3]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2155.groups R2155.strict
  · rw [show r.sourceIndex = 2199 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2155.tape R2155.word (explicit_masks _) R2155.groups
      R2155.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2155.weights by decide +kernel]
        exact R2155.endpoints_ok) (sorted_of_strict _ R2155.strict)

theorem row2156 : RowHistogram (V2K14MovingAffine16.part13[4]) := by
  let r := V2K14MovingAffine16.part13[4]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2156.groups R2156.strict
  · rw [show r.sourceIndex = 2200 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2156.tape R2156.word (explicit_masks _) R2156.groups
      R2156.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2156.weights by decide +kernel]
        exact R2156.endpoints_ok) (sorted_of_strict _ R2156.strict)

theorem row2157 : RowHistogram (V2K14MovingAffine16.part13[5]) := by
  let r := V2K14MovingAffine16.part13[5]
  let s := MidSpectra.shape85
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2157.groups R2157.strict
  · rw [show r.sourceIndex = 2201 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 209 R2157.tape R2157.word (explicit_masks _) R2157.groups
      R2157.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2157.weights by decide +kernel]
        exact R2157.endpoints_ok) (sorted_of_strict _ R2157.strict)

theorem row2158 : RowHistogram (V2K14MovingAffine16.part13[6]) := by
  let r := V2K14MovingAffine16.part13[6]
  let s := MidSpectra.shape85
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2158.groups R2158.strict
  · rw [show r.sourceIndex = 2202 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 209 R2158.tape R2158.word (explicit_masks _) R2158.groups
      R2158.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2158.weights by decide +kernel]
        exact R2158.endpoints_ok) (sorted_of_strict _ R2158.strict)

theorem row2159 : RowHistogram (V2K14MovingAffine16.part13[7]) := by
  let r := V2K14MovingAffine16.part13[7]
  let s := (LargeSpectra.data146.complete LargeSpectra.valid146 LargeSpectra.unique146)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2159.groups R2159.strict
  · rw [show r.sourceIndex = 2203 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2159.tape R2159.word (canonical_masks LargeSpectra.data146 LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid) R2159.groups
      R2159.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2159.weights by decide +kernel]
        exact R2159.endpoints_ok) (sorted_of_strict _ R2159.strict)

theorem V2K14GroupRows269_covered : ∀ r ∈ V2K14MovingAffine16.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2152
  · exact row2153
  · exact row2154
  · exact row2155
  · exact row2156
  · exact row2157
  · exact row2158
  · exact row2159

end DistinctCycleLengths.V2K14Moving.GroupChecks
