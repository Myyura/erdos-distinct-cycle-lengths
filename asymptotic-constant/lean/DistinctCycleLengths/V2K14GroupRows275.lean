module
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2200
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence2201
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence2202
public import DistinctCycleLengths.V2K14LargeTape153
public import DistinctCycleLengths.V2K14GroupEvidence2203
public import DistinctCycleLengths.V2K14MidShape071
public import DistinctCycleLengths.V2K14GroupEvidence2204
public import DistinctCycleLengths.V2K14LargeTape066
public import DistinctCycleLengths.V2K14GroupEvidence2205
public import DistinctCycleLengths.V2K14GroupEvidence2206
public import DistinctCycleLengths.V2K14MidShape041
public import DistinctCycleLengths.V2K14GroupEvidence2207

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2200 : RowHistogram (V2K14MovingAffine17.part3[0]) := by
  let r := V2K14MovingAffine17.part3[0]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2200.groups R2200.strict
  · rw [show r.sourceIndex = 2244 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2200.tape R2200.word (explicit_masks _) R2200.groups
      R2200.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2200.weights by decide +kernel]
        exact R2200.endpoints_ok) (sorted_of_strict _ R2200.strict)

theorem row2201 : RowHistogram (V2K14MovingAffine17.part3[1]) := by
  let r := V2K14MovingAffine17.part3[1]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2201.groups R2201.strict
  · rw [show r.sourceIndex = 2245 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2201.tape R2201.word (explicit_masks _) R2201.groups
      R2201.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2201.weights by decide +kernel]
        exact R2201.endpoints_ok) (sorted_of_strict _ R2201.strict)

theorem row2202 : RowHistogram (V2K14MovingAffine17.part3[2]) := by
  let r := V2K14MovingAffine17.part3[2]
  let s := (LargeSpectra.data153.complete LargeSpectra.valid153 LargeSpectra.unique153)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2202.groups R2202.strict
  · rw [show r.sourceIndex = 2246 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2202.tape R2202.word (canonical_masks LargeSpectra.data153 LargeSpectra.valid153 LargeSpectra.unique153 LargeSpectra.Tape153.bits LargeSpectra.Tape153.valid) R2202.groups
      R2202.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2202.weights by decide +kernel]
        exact R2202.endpoints_ok) (sorted_of_strict _ R2202.strict)

theorem row2203 : RowHistogram (V2K14MovingAffine17.part3[3]) := by
  let r := V2K14MovingAffine17.part3[3]
  let s := MidSpectra.shape71
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2203.groups R2203.strict
  · rw [show r.sourceIndex = 2247 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2203.tape R2203.word (explicit_masks _) R2203.groups
      R2203.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2203.weights by decide +kernel]
        exact R2203.endpoints_ok) (sorted_of_strict _ R2203.strict)

theorem row2204 : RowHistogram (V2K14MovingAffine17.part3[4]) := by
  let r := V2K14MovingAffine17.part3[4]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2204.groups R2204.strict
  · rw [show r.sourceIndex = 2248 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2204.tape R2204.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2204.groups
      R2204.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2204.weights by decide +kernel]
        exact R2204.endpoints_ok) (sorted_of_strict _ R2204.strict)

theorem row2205 : RowHistogram (V2K14MovingAffine17.part3[5]) := by
  let r := V2K14MovingAffine17.part3[5]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2205.groups R2205.strict
  · rw [show r.sourceIndex = 2249 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2205.tape R2205.word (explicit_masks _) R2205.groups
      R2205.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2205.weights by decide +kernel]
        exact R2205.endpoints_ok) (sorted_of_strict _ R2205.strict)

theorem row2206 : RowHistogram (V2K14MovingAffine17.part3[6]) := by
  let r := V2K14MovingAffine17.part3[6]
  let s := MidSpectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2206.groups R2206.strict
  · rw [show r.sourceIndex = 2250 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2206.tape R2206.word (explicit_masks _) R2206.groups
      R2206.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2206.weights by decide +kernel]
        exact R2206.endpoints_ok) (sorted_of_strict _ R2206.strict)

theorem row2207 : RowHistogram (V2K14MovingAffine17.part3[7]) := by
  let r := V2K14MovingAffine17.part3[7]
  let s := MidSpectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2207.groups R2207.strict
  · rw [show r.sourceIndex = 2251 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2207.tape R2207.word (explicit_masks _) R2207.groups
      R2207.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2207.weights by decide +kernel]
        exact R2207.endpoints_ok) (sorted_of_strict _ R2207.strict)

theorem V2K14GroupRows275_covered : ∀ r ∈ V2K14MovingAffine17.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2200
  · exact row2201
  · exact row2202
  · exact row2203
  · exact row2204
  · exact row2205
  · exact row2206
  · exact row2207

end DistinctCycleLengths.V2K14Moving.GroupChecks
