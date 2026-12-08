module
public import DistinctCycleLengths.V2K14MovingAffine17
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2176
public import DistinctCycleLengths.V2K14MidShape110
public import DistinctCycleLengths.V2K14GroupEvidence2177
public import DistinctCycleLengths.V2K14MidShape013
public import DistinctCycleLengths.V2K14GroupEvidence2178
public import DistinctCycleLengths.V2K14GroupEvidence2179
public import DistinctCycleLengths.V2K14GroupEvidence2180
public import DistinctCycleLengths.V2K14MidShape039
public import DistinctCycleLengths.V2K14GroupEvidence2181
public import DistinctCycleLengths.V2K14MidShape077
public import DistinctCycleLengths.V2K14GroupEvidence2182
public import DistinctCycleLengths.V2K14GroupEvidence2183
public import DistinctCycleLengths.V2K14LargeTape028

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2176 : RowHistogram (V2K14MovingAffine17.part0[0]) := by
  let r := V2K14MovingAffine17.part0[0]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2176.groups R2176.strict
  · rw [show r.sourceIndex = 2220 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R2176.tape R2176.word (explicit_masks _) R2176.groups
      R2176.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2176.weights by decide +kernel]
        exact R2176.endpoints_ok) (sorted_of_strict _ R2176.strict)

theorem row2177 : RowHistogram (V2K14MovingAffine17.part0[1]) := by
  let r := V2K14MovingAffine17.part0[1]
  let s := MidSpectra.shape13
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2177.groups R2177.strict
  · rw [show r.sourceIndex = 2221 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2177.tape R2177.word (explicit_masks _) R2177.groups
      R2177.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2177.weights by decide +kernel]
        exact R2177.endpoints_ok) (sorted_of_strict _ R2177.strict)

theorem row2178 : RowHistogram (V2K14MovingAffine17.part0[2]) := by
  let r := V2K14MovingAffine17.part0[2]
  let s := MidSpectra.shape13
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2178.groups R2178.strict
  · rw [show r.sourceIndex = 2222 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2178.tape R2178.word (explicit_masks _) R2178.groups
      R2178.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2178.weights by decide +kernel]
        exact R2178.endpoints_ok) (sorted_of_strict _ R2178.strict)

theorem row2179 : RowHistogram (V2K14MovingAffine17.part0[3]) := by
  let r := V2K14MovingAffine17.part0[3]
  let s := MidSpectra.shape13
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2179.groups R2179.strict
  · rw [show r.sourceIndex = 2223 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2179.tape R2179.word (explicit_masks _) R2179.groups
      R2179.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2179.weights by decide +kernel]
        exact R2179.endpoints_ok) (sorted_of_strict _ R2179.strict)

theorem row2180 : RowHistogram (V2K14MovingAffine17.part0[4]) := by
  let r := V2K14MovingAffine17.part0[4]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2180.groups R2180.strict
  · rw [show r.sourceIndex = 2224 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2180.tape R2180.word (explicit_masks _) R2180.groups
      R2180.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2180.weights by decide +kernel]
        exact R2180.endpoints_ok) (sorted_of_strict _ R2180.strict)

theorem row2181 : RowHistogram (V2K14MovingAffine17.part0[5]) := by
  let r := V2K14MovingAffine17.part0[5]
  let s := MidSpectra.shape77
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2181.groups R2181.strict
  · rw [show r.sourceIndex = 2225 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2181.tape R2181.word (explicit_masks _) R2181.groups
      R2181.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2181.weights by decide +kernel]
        exact R2181.endpoints_ok) (sorted_of_strict _ R2181.strict)

theorem row2182 : RowHistogram (V2K14MovingAffine17.part0[6]) := by
  let r := V2K14MovingAffine17.part0[6]
  let s := MidSpectra.shape77
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2182.groups R2182.strict
  · rw [show r.sourceIndex = 2226 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2182.tape R2182.word (explicit_masks _) R2182.groups
      R2182.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2182.weights by decide +kernel]
        exact R2182.endpoints_ok) (sorted_of_strict _ R2182.strict)

theorem row2183 : RowHistogram (V2K14MovingAffine17.part0[7]) := by
  let r := V2K14MovingAffine17.part0[7]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2183.groups R2183.strict
  · rw [show r.sourceIndex = 2227 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2183.tape R2183.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R2183.groups
      R2183.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2183.weights by decide +kernel]
        exact R2183.endpoints_ok) (sorted_of_strict _ R2183.strict)

theorem V2K14GroupRows272_covered : ∀ r ∈ V2K14MovingAffine17.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2176
  · exact row2177
  · exact row2178
  · exact row2179
  · exact row2180
  · exact row2181
  · exact row2182
  · exact row2183

end DistinctCycleLengths.V2K14Moving.GroupChecks
