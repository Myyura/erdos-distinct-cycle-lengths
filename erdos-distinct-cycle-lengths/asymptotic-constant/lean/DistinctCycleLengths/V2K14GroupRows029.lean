module
public import DistinctCycleLengths.V2K14MovingAffine01
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0232
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0233
public import DistinctCycleLengths.V2K14GroupEvidence0234
public import DistinctCycleLengths.V2K14GroupEvidence0235
public import DistinctCycleLengths.V2K14GroupEvidence0236
public import DistinctCycleLengths.V2K14GroupEvidence0237
public import DistinctCycleLengths.V2K14GroupEvidence0238
public import DistinctCycleLengths.V2K14GroupEvidence0239
public import DistinctCycleLengths.V2K14Shape29

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row232 : RowHistogram (V2K14MovingAffine01.part13[0]) := by
  let r := V2K14MovingAffine01.part13[0]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R232.groups R232.strict
  · rw [show r.sourceIndex = 263 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R232.tape R232.word (explicit_masks _) R232.groups
      R232.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R232.weights by decide +kernel]
        exact R232.endpoints_ok) (sorted_of_strict _ R232.strict)

theorem row233 : RowHistogram (V2K14MovingAffine01.part13[1]) := by
  let r := V2K14MovingAffine01.part13[1]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R233.groups R233.strict
  · rw [show r.sourceIndex = 264 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R233.tape R233.word (explicit_masks _) R233.groups
      R233.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R233.weights by decide +kernel]
        exact R233.endpoints_ok) (sorted_of_strict _ R233.strict)

theorem row234 : RowHistogram (V2K14MovingAffine01.part13[2]) := by
  let r := V2K14MovingAffine01.part13[2]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R234.groups R234.strict
  · rw [show r.sourceIndex = 265 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R234.tape R234.word (explicit_masks _) R234.groups
      R234.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R234.weights by decide +kernel]
        exact R234.endpoints_ok) (sorted_of_strict _ R234.strict)

theorem row235 : RowHistogram (V2K14MovingAffine01.part13[3]) := by
  let r := V2K14MovingAffine01.part13[3]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R235.groups R235.strict
  · rw [show r.sourceIndex = 266 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R235.tape R235.word (explicit_masks _) R235.groups
      R235.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R235.weights by decide +kernel]
        exact R235.endpoints_ok) (sorted_of_strict _ R235.strict)

theorem row236 : RowHistogram (V2K14MovingAffine01.part13[4]) := by
  let r := V2K14MovingAffine01.part13[4]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R236.groups R236.strict
  · rw [show r.sourceIndex = 267 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R236.tape R236.word (explicit_masks _) R236.groups
      R236.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R236.weights by decide +kernel]
        exact R236.endpoints_ok) (sorted_of_strict _ R236.strict)

theorem row237 : RowHistogram (V2K14MovingAffine01.part13[5]) := by
  let r := V2K14MovingAffine01.part13[5]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R237.groups R237.strict
  · rw [show r.sourceIndex = 268 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R237.tape R237.word (explicit_masks _) R237.groups
      R237.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R237.weights by decide +kernel]
        exact R237.endpoints_ok) (sorted_of_strict _ R237.strict)

theorem row238 : RowHistogram (V2K14MovingAffine01.part13[6]) := by
  let r := V2K14MovingAffine01.part13[6]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R238.groups R238.strict
  · rw [show r.sourceIndex = 269 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R238.tape R238.word (explicit_masks _) R238.groups
      R238.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R238.weights by decide +kernel]
        exact R238.endpoints_ok) (sorted_of_strict _ R238.strict)

theorem row239 : RowHistogram (V2K14MovingAffine01.part13[7]) := by
  let r := V2K14MovingAffine01.part13[7]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R239.groups R239.strict
  · rw [show r.sourceIndex = 270 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R239.tape R239.word (explicit_masks _) R239.groups
      R239.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R239.weights by decide +kernel]
        exact R239.endpoints_ok) (sorted_of_strict _ R239.strict)

theorem V2K14GroupRows029_covered : ∀ r ∈ V2K14MovingAffine01.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row232
  · exact row233
  · exact row234
  · exact row235
  · exact row236
  · exact row237
  · exact row238
  · exact row239

end DistinctCycleLengths.V2K14Moving.GroupChecks
