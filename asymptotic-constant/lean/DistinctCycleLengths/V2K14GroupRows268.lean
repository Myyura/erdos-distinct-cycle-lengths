module
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2144
public import DistinctCycleLengths.V2K14MidShape105
public import DistinctCycleLengths.V2K14GroupEvidence2145
public import DistinctCycleLengths.V2K14GroupEvidence2146
public import DistinctCycleLengths.V2K14MidShape072
public import DistinctCycleLengths.V2K14GroupEvidence2147
public import DistinctCycleLengths.V2K14MidShape061
public import DistinctCycleLengths.V2K14GroupEvidence2148
public import DistinctCycleLengths.V2K14GroupEvidence2149
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14GroupEvidence2150
public import DistinctCycleLengths.V2K14MidShape039
public import DistinctCycleLengths.V2K14GroupEvidence2151

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2144 : RowHistogram (V2K14MovingAffine16.part12[0]) := by
  let r := V2K14MovingAffine16.part12[0]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2144.groups R2144.strict
  · rw [show r.sourceIndex = 2188 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2144.tape R2144.word (explicit_masks _) R2144.groups
      R2144.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2144.weights by decide +kernel]
        exact R2144.endpoints_ok) (sorted_of_strict _ R2144.strict)

theorem row2145 : RowHistogram (V2K14MovingAffine16.part12[1]) := by
  let r := V2K14MovingAffine16.part12[1]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2145.groups R2145.strict
  · rw [show r.sourceIndex = 2189 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2145.tape R2145.word (explicit_masks _) R2145.groups
      R2145.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2145.weights by decide +kernel]
        exact R2145.endpoints_ok) (sorted_of_strict _ R2145.strict)

theorem row2146 : RowHistogram (V2K14MovingAffine16.part12[2]) := by
  let r := V2K14MovingAffine16.part12[2]
  let s := MidSpectra.shape72
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2146.groups R2146.strict
  · rw [show r.sourceIndex = 2190 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 194 R2146.tape R2146.word (explicit_masks _) R2146.groups
      R2146.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2146.weights by decide +kernel]
        exact R2146.endpoints_ok) (sorted_of_strict _ R2146.strict)

theorem row2147 : RowHistogram (V2K14MovingAffine16.part12[3]) := by
  let r := V2K14MovingAffine16.part12[3]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2147.groups R2147.strict
  · rw [show r.sourceIndex = 2191 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2147.tape R2147.word (explicit_masks _) R2147.groups
      R2147.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2147.weights by decide +kernel]
        exact R2147.endpoints_ok) (sorted_of_strict _ R2147.strict)

theorem row2148 : RowHistogram (V2K14MovingAffine16.part12[4]) := by
  let r := V2K14MovingAffine16.part12[4]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2148.groups R2148.strict
  · rw [show r.sourceIndex = 2192 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2148.tape R2148.word (explicit_masks _) R2148.groups
      R2148.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2148.weights by decide +kernel]
        exact R2148.endpoints_ok) (sorted_of_strict _ R2148.strict)

theorem row2149 : RowHistogram (V2K14MovingAffine16.part12[5]) := by
  let r := V2K14MovingAffine16.part12[5]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2149.groups R2149.strict
  · rw [show r.sourceIndex = 2193 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R2149.tape R2149.word (explicit_masks _) R2149.groups
      R2149.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2149.weights by decide +kernel]
        exact R2149.endpoints_ok) (sorted_of_strict _ R2149.strict)

theorem row2150 : RowHistogram (V2K14MovingAffine16.part12[6]) := by
  let r := V2K14MovingAffine16.part12[6]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2150.groups R2150.strict
  · rw [show r.sourceIndex = 2194 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2150.tape R2150.word (explicit_masks _) R2150.groups
      R2150.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2150.weights by decide +kernel]
        exact R2150.endpoints_ok) (sorted_of_strict _ R2150.strict)

theorem row2151 : RowHistogram (V2K14MovingAffine16.part12[7]) := by
  let r := V2K14MovingAffine16.part12[7]
  let s := MidSpectra.shape39
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2151.groups R2151.strict
  · rw [show r.sourceIndex = 2195 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2151.tape R2151.word (explicit_masks _) R2151.groups
      R2151.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2151.weights by decide +kernel]
        exact R2151.endpoints_ok) (sorted_of_strict _ R2151.strict)

theorem V2K14GroupRows268_covered : ∀ r ∈ V2K14MovingAffine16.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2144
  · exact row2145
  · exact row2146
  · exact row2147
  · exact row2148
  · exact row2149
  · exact row2150
  · exact row2151

end DistinctCycleLengths.V2K14Moving.GroupChecks
