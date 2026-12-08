module
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2136
public import DistinctCycleLengths.V2K14MidShape003
public import DistinctCycleLengths.V2K14GroupEvidence2137
public import DistinctCycleLengths.V2K14GroupEvidence2138
public import DistinctCycleLengths.V2K14GroupEvidence2139
public import DistinctCycleLengths.V2K14GroupEvidence2140
public import DistinctCycleLengths.V2K14MidShape022
public import DistinctCycleLengths.V2K14GroupEvidence2141
public import DistinctCycleLengths.V2K14GroupEvidence2142
public import DistinctCycleLengths.V2K14MidShape021
public import DistinctCycleLengths.V2K14GroupEvidence2143
public import DistinctCycleLengths.V2K14MidShape056

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2136 : RowHistogram (V2K14MovingAffine16.part11[0]) := by
  let r := V2K14MovingAffine16.part11[0]
  let s := MidSpectra.shape3
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2136.groups R2136.strict
  · rw [show r.sourceIndex = 2180 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2136.tape R2136.word (explicit_masks _) R2136.groups
      R2136.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2136.weights by decide +kernel]
        exact R2136.endpoints_ok) (sorted_of_strict _ R2136.strict)

theorem row2137 : RowHistogram (V2K14MovingAffine16.part11[1]) := by
  let r := V2K14MovingAffine16.part11[1]
  let s := MidSpectra.shape3
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2137.groups R2137.strict
  · rw [show r.sourceIndex = 2181 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2137.tape R2137.word (explicit_masks _) R2137.groups
      R2137.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2137.weights by decide +kernel]
        exact R2137.endpoints_ok) (sorted_of_strict _ R2137.strict)

theorem row2138 : RowHistogram (V2K14MovingAffine16.part11[2]) := by
  let r := V2K14MovingAffine16.part11[2]
  let s := MidSpectra.shape3
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2138.groups R2138.strict
  · rw [show r.sourceIndex = 2182 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2138.tape R2138.word (explicit_masks _) R2138.groups
      R2138.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2138.weights by decide +kernel]
        exact R2138.endpoints_ok) (sorted_of_strict _ R2138.strict)

theorem row2139 : RowHistogram (V2K14MovingAffine16.part11[3]) := by
  let r := V2K14MovingAffine16.part11[3]
  let s := MidSpectra.shape3
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2139.groups R2139.strict
  · rw [show r.sourceIndex = 2183 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2139.tape R2139.word (explicit_masks _) R2139.groups
      R2139.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2139.weights by decide +kernel]
        exact R2139.endpoints_ok) (sorted_of_strict _ R2139.strict)

theorem row2140 : RowHistogram (V2K14MovingAffine16.part11[4]) := by
  let r := V2K14MovingAffine16.part11[4]
  let s := MidSpectra.shape22
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2140.groups R2140.strict
  · rw [show r.sourceIndex = 2184 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2140.tape R2140.word (explicit_masks _) R2140.groups
      R2140.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2140.weights by decide +kernel]
        exact R2140.endpoints_ok) (sorted_of_strict _ R2140.strict)

theorem row2141 : RowHistogram (V2K14MovingAffine16.part11[5]) := by
  let r := V2K14MovingAffine16.part11[5]
  let s := MidSpectra.shape22
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2141.groups R2141.strict
  · rw [show r.sourceIndex = 2185 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2141.tape R2141.word (explicit_masks _) R2141.groups
      R2141.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2141.weights by decide +kernel]
        exact R2141.endpoints_ok) (sorted_of_strict _ R2141.strict)

theorem row2142 : RowHistogram (V2K14MovingAffine16.part11[6]) := by
  let r := V2K14MovingAffine16.part11[6]
  let s := MidSpectra.shape21
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2142.groups R2142.strict
  · rw [show r.sourceIndex = 2186 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2142.tape R2142.word (explicit_masks _) R2142.groups
      R2142.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2142.weights by decide +kernel]
        exact R2142.endpoints_ok) (sorted_of_strict _ R2142.strict)

theorem row2143 : RowHistogram (V2K14MovingAffine16.part11[7]) := by
  let r := V2K14MovingAffine16.part11[7]
  let s := MidSpectra.shape56
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2143.groups R2143.strict
  · rw [show r.sourceIndex = 2187 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 209 R2143.tape R2143.word (explicit_masks _) R2143.groups
      R2143.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2143.weights by decide +kernel]
        exact R2143.endpoints_ok) (sorted_of_strict _ R2143.strict)

theorem V2K14GroupRows267_covered : ∀ r ∈ V2K14MovingAffine16.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2136
  · exact row2137
  · exact row2138
  · exact row2139
  · exact row2140
  · exact row2141
  · exact row2142
  · exact row2143

end DistinctCycleLengths.V2K14Moving.GroupChecks
