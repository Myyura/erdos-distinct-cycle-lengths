module
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2160
public import DistinctCycleLengths.V2K14LargeTape146
public import DistinctCycleLengths.V2K14GroupEvidence2161
public import DistinctCycleLengths.V2K14MidShape041
public import DistinctCycleLengths.V2K14GroupEvidence2162
public import DistinctCycleLengths.V2K14LargeTape066
public import DistinctCycleLengths.V2K14GroupEvidence2163
public import DistinctCycleLengths.V2K14GroupEvidence2164
public import DistinctCycleLengths.V2K14GroupEvidence2165
public import DistinctCycleLengths.V2K14MidShape072
public import DistinctCycleLengths.V2K14GroupEvidence2166
public import DistinctCycleLengths.V2K14LargeTape153
public import DistinctCycleLengths.V2K14GroupEvidence2167
public import DistinctCycleLengths.V2K14MidShape004

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2160 : RowHistogram (V2K14MovingAffine16.part14[0]) := by
  let r := V2K14MovingAffine16.part14[0]
  let s := (LargeSpectra.data146.complete LargeSpectra.valid146 LargeSpectra.unique146)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2160.groups R2160.strict
  · rw [show r.sourceIndex = 2204 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2160.tape R2160.word (canonical_masks LargeSpectra.data146 LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid) R2160.groups
      R2160.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2160.weights by decide +kernel]
        exact R2160.endpoints_ok) (sorted_of_strict _ R2160.strict)

theorem row2161 : RowHistogram (V2K14MovingAffine16.part14[1]) := by
  let r := V2K14MovingAffine16.part14[1]
  let s := MidSpectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2161.groups R2161.strict
  · rw [show r.sourceIndex = 2205 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2161.tape R2161.word (explicit_masks _) R2161.groups
      R2161.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2161.weights by decide +kernel]
        exact R2161.endpoints_ok) (sorted_of_strict _ R2161.strict)

theorem row2162 : RowHistogram (V2K14MovingAffine16.part14[2]) := by
  let r := V2K14MovingAffine16.part14[2]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2162.groups R2162.strict
  · rw [show r.sourceIndex = 2206 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2162.tape R2162.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2162.groups
      R2162.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2162.weights by decide +kernel]
        exact R2162.endpoints_ok) (sorted_of_strict _ R2162.strict)

theorem row2163 : RowHistogram (V2K14MovingAffine16.part14[3]) := by
  let r := V2K14MovingAffine16.part14[3]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2163.groups R2163.strict
  · rw [show r.sourceIndex = 2207 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2163.tape R2163.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2163.groups
      R2163.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2163.weights by decide +kernel]
        exact R2163.endpoints_ok) (sorted_of_strict _ R2163.strict)

theorem row2164 : RowHistogram (V2K14MovingAffine16.part14[4]) := by
  let r := V2K14MovingAffine16.part14[4]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2164.groups R2164.strict
  · rw [show r.sourceIndex = 2208 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2164.tape R2164.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2164.groups
      R2164.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2164.weights by decide +kernel]
        exact R2164.endpoints_ok) (sorted_of_strict _ R2164.strict)

theorem row2165 : RowHistogram (V2K14MovingAffine16.part14[5]) := by
  let r := V2K14MovingAffine16.part14[5]
  let s := MidSpectra.shape72
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2165.groups R2165.strict
  · rw [show r.sourceIndex = 2209 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 194 R2165.tape R2165.word (explicit_masks _) R2165.groups
      R2165.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2165.weights by decide +kernel]
        exact R2165.endpoints_ok) (sorted_of_strict _ R2165.strict)

theorem row2166 : RowHistogram (V2K14MovingAffine16.part14[6]) := by
  let r := V2K14MovingAffine16.part14[6]
  let s := (LargeSpectra.data153.complete LargeSpectra.valid153 LargeSpectra.unique153)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2166.groups R2166.strict
  · rw [show r.sourceIndex = 2210 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2166.tape R2166.word (canonical_masks LargeSpectra.data153 LargeSpectra.valid153 LargeSpectra.unique153 LargeSpectra.Tape153.bits LargeSpectra.Tape153.valid) R2166.groups
      R2166.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2166.weights by decide +kernel]
        exact R2166.endpoints_ok) (sorted_of_strict _ R2166.strict)

theorem row2167 : RowHistogram (V2K14MovingAffine16.part14[7]) := by
  let r := V2K14MovingAffine16.part14[7]
  let s := MidSpectra.shape4
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2167.groups R2167.strict
  · rw [show r.sourceIndex = 2211 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2167.tape R2167.word (explicit_masks _) R2167.groups
      R2167.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2167.weights by decide +kernel]
        exact R2167.endpoints_ok) (sorted_of_strict _ R2167.strict)

theorem V2K14GroupRows270_covered : ∀ r ∈ V2K14MovingAffine16.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2160
  · exact row2161
  · exact row2162
  · exact row2163
  · exact row2164
  · exact row2165
  · exact row2166
  · exact row2167

end DistinctCycleLengths.V2K14Moving.GroupChecks
