module
public import DistinctCycleLengths.V2K14MovingAffine02
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0344
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0345
public import DistinctCycleLengths.V2K14GroupEvidence0346
public import DistinctCycleLengths.V2K14GroupEvidence0347
public import DistinctCycleLengths.V2K14GroupEvidence0348
public import DistinctCycleLengths.V2K14GroupEvidence0349
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence0350
public import DistinctCycleLengths.V2K14GroupEvidence0351
public import DistinctCycleLengths.V2K14Shape16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row344 : RowHistogram (V2K14MovingAffine02.part11[0]) := by
  let r := V2K14MovingAffine02.part11[0]
  let s := Spectra.shape3
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R344.groups R344.strict
  · rw [show r.sourceIndex = 375 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R344.tape R344.word (explicit_masks _) R344.groups
      R344.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R344.weights by decide +kernel]
        exact R344.endpoints_ok) (sorted_of_strict _ R344.strict)

theorem row345 : RowHistogram (V2K14MovingAffine02.part11[1]) := by
  let r := V2K14MovingAffine02.part11[1]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R345.groups R345.strict
  · rw [show r.sourceIndex = 376 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R345.tape R345.word (explicit_masks _) R345.groups
      R345.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R345.weights by decide +kernel]
        exact R345.endpoints_ok) (sorted_of_strict _ R345.strict)

theorem row346 : RowHistogram (V2K14MovingAffine02.part11[2]) := by
  let r := V2K14MovingAffine02.part11[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R346.groups R346.strict
  · rw [show r.sourceIndex = 377 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R346.tape R346.word (explicit_masks _) R346.groups
      R346.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R346.weights by decide +kernel]
        exact R346.endpoints_ok) (sorted_of_strict _ R346.strict)

theorem row347 : RowHistogram (V2K14MovingAffine02.part11[3]) := by
  let r := V2K14MovingAffine02.part11[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R347.groups R347.strict
  · rw [show r.sourceIndex = 378 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R347.tape R347.word (explicit_masks _) R347.groups
      R347.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R347.weights by decide +kernel]
        exact R347.endpoints_ok) (sorted_of_strict _ R347.strict)

theorem row348 : RowHistogram (V2K14MovingAffine02.part11[4]) := by
  let r := V2K14MovingAffine02.part11[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R348.groups R348.strict
  · rw [show r.sourceIndex = 379 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R348.tape R348.word (explicit_masks _) R348.groups
      R348.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R348.weights by decide +kernel]
        exact R348.endpoints_ok) (sorted_of_strict _ R348.strict)

theorem row349 : RowHistogram (V2K14MovingAffine02.part11[5]) := by
  let r := V2K14MovingAffine02.part11[5]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R349.groups R349.strict
  · rw [show r.sourceIndex = 380 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R349.tape R349.word (explicit_masks _) R349.groups
      R349.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R349.weights by decide +kernel]
        exact R349.endpoints_ok) (sorted_of_strict _ R349.strict)

theorem row350 : RowHistogram (V2K14MovingAffine02.part11[6]) := by
  let r := V2K14MovingAffine02.part11[6]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R350.groups R350.strict
  · rw [show r.sourceIndex = 381 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R350.tape R350.word (explicit_masks _) R350.groups
      R350.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R350.weights by decide +kernel]
        exact R350.endpoints_ok) (sorted_of_strict _ R350.strict)

theorem row351 : RowHistogram (V2K14MovingAffine02.part11[7]) := by
  let r := V2K14MovingAffine02.part11[7]
  let s := Spectra.shape65
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R351.groups R351.strict
  · rw [show r.sourceIndex = 382 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R351.tape R351.word (explicit_masks _) R351.groups
      R351.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R351.weights by decide +kernel]
        exact R351.endpoints_ok) (sorted_of_strict _ R351.strict)

theorem V2K14GroupRows043_covered : ∀ r ∈ V2K14MovingAffine02.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row344
  · exact row345
  · exact row346
  · exact row347
  · exact row348
  · exact row349
  · exact row350
  · exact row351

end DistinctCycleLengths.V2K14Moving.GroupChecks
