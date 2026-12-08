module
public import DistinctCycleLengths.V2K14MovingAffine02
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0256
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0257
public import DistinctCycleLengths.V2K14GroupEvidence0258
public import DistinctCycleLengths.V2K14GroupEvidence0259
public import DistinctCycleLengths.V2K14GroupEvidence0260
public import DistinctCycleLengths.V2K14GroupEvidence0261
public import DistinctCycleLengths.V2K14GroupEvidence0262
public import DistinctCycleLengths.V2K14Shape21
public import DistinctCycleLengths.V2K14GroupEvidence0263

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row256 : RowHistogram (V2K14MovingAffine02.part0[0]) := by
  let r := V2K14MovingAffine02.part0[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R256.groups R256.strict
  · rw [show r.sourceIndex = 287 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R256.tape R256.word (explicit_masks _) R256.groups
      R256.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R256.weights by decide +kernel]
        exact R256.endpoints_ok) (sorted_of_strict _ R256.strict)

theorem row257 : RowHistogram (V2K14MovingAffine02.part0[1]) := by
  let r := V2K14MovingAffine02.part0[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R257.groups R257.strict
  · rw [show r.sourceIndex = 288 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R257.tape R257.word (explicit_masks _) R257.groups
      R257.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R257.weights by decide +kernel]
        exact R257.endpoints_ok) (sorted_of_strict _ R257.strict)

theorem row258 : RowHistogram (V2K14MovingAffine02.part0[2]) := by
  let r := V2K14MovingAffine02.part0[2]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R258.groups R258.strict
  · rw [show r.sourceIndex = 289 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R258.tape R258.word (explicit_masks _) R258.groups
      R258.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R258.weights by decide +kernel]
        exact R258.endpoints_ok) (sorted_of_strict _ R258.strict)

theorem row259 : RowHistogram (V2K14MovingAffine02.part0[3]) := by
  let r := V2K14MovingAffine02.part0[3]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R259.groups R259.strict
  · rw [show r.sourceIndex = 290 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R259.tape R259.word (explicit_masks _) R259.groups
      R259.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R259.weights by decide +kernel]
        exact R259.endpoints_ok) (sorted_of_strict _ R259.strict)

theorem row260 : RowHistogram (V2K14MovingAffine02.part0[4]) := by
  let r := V2K14MovingAffine02.part0[4]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R260.groups R260.strict
  · rw [show r.sourceIndex = 291 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R260.tape R260.word (explicit_masks _) R260.groups
      R260.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R260.weights by decide +kernel]
        exact R260.endpoints_ok) (sorted_of_strict _ R260.strict)

theorem row261 : RowHistogram (V2K14MovingAffine02.part0[5]) := by
  let r := V2K14MovingAffine02.part0[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R261.groups R261.strict
  · rw [show r.sourceIndex = 292 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R261.tape R261.word (explicit_masks _) R261.groups
      R261.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R261.weights by decide +kernel]
        exact R261.endpoints_ok) (sorted_of_strict _ R261.strict)

theorem row262 : RowHistogram (V2K14MovingAffine02.part0[6]) := by
  let r := V2K14MovingAffine02.part0[6]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R262.groups R262.strict
  · rw [show r.sourceIndex = 293 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R262.tape R262.word (explicit_masks _) R262.groups
      R262.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R262.weights by decide +kernel]
        exact R262.endpoints_ok) (sorted_of_strict _ R262.strict)

theorem row263 : RowHistogram (V2K14MovingAffine02.part0[7]) := by
  let r := V2K14MovingAffine02.part0[7]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R263.groups R263.strict
  · rw [show r.sourceIndex = 294 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R263.tape R263.word (explicit_masks _) R263.groups
      R263.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R263.weights by decide +kernel]
        exact R263.endpoints_ok) (sorted_of_strict _ R263.strict)

theorem V2K14GroupRows032_covered : ∀ r ∈ V2K14MovingAffine02.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row256
  · exact row257
  · exact row258
  · exact row259
  · exact row260
  · exact row261
  · exact row262
  · exact row263

end DistinctCycleLengths.V2K14Moving.GroupChecks
