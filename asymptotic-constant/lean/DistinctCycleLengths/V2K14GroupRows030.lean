module
public import DistinctCycleLengths.V2K14MovingAffine01
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0240
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0241
public import DistinctCycleLengths.V2K14GroupEvidence0242
public import DistinctCycleLengths.V2K14GroupEvidence0243
public import DistinctCycleLengths.V2K14GroupEvidence0244
public import DistinctCycleLengths.V2K14GroupEvidence0245
public import DistinctCycleLengths.V2K14GroupEvidence0246
public import DistinctCycleLengths.V2K14GroupEvidence0247

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row240 : RowHistogram (V2K14MovingAffine01.part14[0]) := by
  let r := V2K14MovingAffine01.part14[0]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R240.groups R240.strict
  · rw [show r.sourceIndex = 271 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R240.tape R240.word (explicit_masks _) R240.groups
      R240.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R240.weights by decide +kernel]
        exact R240.endpoints_ok) (sorted_of_strict _ R240.strict)

theorem row241 : RowHistogram (V2K14MovingAffine01.part14[1]) := by
  let r := V2K14MovingAffine01.part14[1]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R241.groups R241.strict
  · rw [show r.sourceIndex = 272 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R241.tape R241.word (explicit_masks _) R241.groups
      R241.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R241.weights by decide +kernel]
        exact R241.endpoints_ok) (sorted_of_strict _ R241.strict)

theorem row242 : RowHistogram (V2K14MovingAffine01.part14[2]) := by
  let r := V2K14MovingAffine01.part14[2]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R242.groups R242.strict
  · rw [show r.sourceIndex = 273 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R242.tape R242.word (explicit_masks _) R242.groups
      R242.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R242.weights by decide +kernel]
        exact R242.endpoints_ok) (sorted_of_strict _ R242.strict)

theorem row243 : RowHistogram (V2K14MovingAffine01.part14[3]) := by
  let r := V2K14MovingAffine01.part14[3]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R243.groups R243.strict
  · rw [show r.sourceIndex = 274 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R243.tape R243.word (explicit_masks _) R243.groups
      R243.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R243.weights by decide +kernel]
        exact R243.endpoints_ok) (sorted_of_strict _ R243.strict)

theorem row244 : RowHistogram (V2K14MovingAffine01.part14[4]) := by
  let r := V2K14MovingAffine01.part14[4]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R244.groups R244.strict
  · rw [show r.sourceIndex = 275 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R244.tape R244.word (explicit_masks _) R244.groups
      R244.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R244.weights by decide +kernel]
        exact R244.endpoints_ok) (sorted_of_strict _ R244.strict)

theorem row245 : RowHistogram (V2K14MovingAffine01.part14[5]) := by
  let r := V2K14MovingAffine01.part14[5]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R245.groups R245.strict
  · rw [show r.sourceIndex = 276 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R245.tape R245.word (explicit_masks _) R245.groups
      R245.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R245.weights by decide +kernel]
        exact R245.endpoints_ok) (sorted_of_strict _ R245.strict)

theorem row246 : RowHistogram (V2K14MovingAffine01.part14[6]) := by
  let r := V2K14MovingAffine01.part14[6]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R246.groups R246.strict
  · rw [show r.sourceIndex = 277 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R246.tape R246.word (explicit_masks _) R246.groups
      R246.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R246.weights by decide +kernel]
        exact R246.endpoints_ok) (sorted_of_strict _ R246.strict)

theorem row247 : RowHistogram (V2K14MovingAffine01.part14[7]) := by
  let r := V2K14MovingAffine01.part14[7]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R247.groups R247.strict
  · rw [show r.sourceIndex = 278 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R247.tape R247.word (explicit_masks _) R247.groups
      R247.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R247.weights by decide +kernel]
        exact R247.endpoints_ok) (sorted_of_strict _ R247.strict)

theorem V2K14GroupRows030_covered : ∀ r ∈ V2K14MovingAffine01.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row240
  · exact row241
  · exact row242
  · exact row243
  · exact row244
  · exact row245
  · exact row246
  · exact row247

end DistinctCycleLengths.V2K14Moving.GroupChecks
