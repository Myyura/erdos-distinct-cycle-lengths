module
public import DistinctCycleLengths.V2K14MovingAffine02
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0328
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0329
public import DistinctCycleLengths.V2K14GroupEvidence0330
public import DistinctCycleLengths.V2K14GroupEvidence0331
public import DistinctCycleLengths.V2K14GroupEvidence0332
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence0333
public import DistinctCycleLengths.V2K14GroupEvidence0334
public import DistinctCycleLengths.V2K14GroupEvidence0335

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row328 : RowHistogram (V2K14MovingAffine02.part9[0]) := by
  let r := V2K14MovingAffine02.part9[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R328.groups R328.strict
  · rw [show r.sourceIndex = 359 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R328.tape R328.word (explicit_masks _) R328.groups
      R328.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R328.weights by decide +kernel]
        exact R328.endpoints_ok) (sorted_of_strict _ R328.strict)

theorem row329 : RowHistogram (V2K14MovingAffine02.part9[1]) := by
  let r := V2K14MovingAffine02.part9[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R329.groups R329.strict
  · rw [show r.sourceIndex = 360 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R329.tape R329.word (explicit_masks _) R329.groups
      R329.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R329.weights by decide +kernel]
        exact R329.endpoints_ok) (sorted_of_strict _ R329.strict)

theorem row330 : RowHistogram (V2K14MovingAffine02.part9[2]) := by
  let r := V2K14MovingAffine02.part9[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R330.groups R330.strict
  · rw [show r.sourceIndex = 361 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R330.tape R330.word (explicit_masks _) R330.groups
      R330.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R330.weights by decide +kernel]
        exact R330.endpoints_ok) (sorted_of_strict _ R330.strict)

theorem row331 : RowHistogram (V2K14MovingAffine02.part9[3]) := by
  let r := V2K14MovingAffine02.part9[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R331.groups R331.strict
  · rw [show r.sourceIndex = 362 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R331.tape R331.word (explicit_masks _) R331.groups
      R331.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R331.weights by decide +kernel]
        exact R331.endpoints_ok) (sorted_of_strict _ R331.strict)

theorem row332 : RowHistogram (V2K14MovingAffine02.part9[4]) := by
  let r := V2K14MovingAffine02.part9[4]
  let s := Spectra.shape5
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R332.groups R332.strict
  · rw [show r.sourceIndex = 363 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R332.tape R332.word (explicit_masks _) R332.groups
      R332.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R332.weights by decide +kernel]
        exact R332.endpoints_ok) (sorted_of_strict _ R332.strict)

theorem row333 : RowHistogram (V2K14MovingAffine02.part9[5]) := by
  let r := V2K14MovingAffine02.part9[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R333.groups R333.strict
  · rw [show r.sourceIndex = 364 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R333.tape R333.word (explicit_masks _) R333.groups
      R333.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R333.weights by decide +kernel]
        exact R333.endpoints_ok) (sorted_of_strict _ R333.strict)

theorem row334 : RowHistogram (V2K14MovingAffine02.part9[6]) := by
  let r := V2K14MovingAffine02.part9[6]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R334.groups R334.strict
  · rw [show r.sourceIndex = 365 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R334.tape R334.word (explicit_masks _) R334.groups
      R334.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R334.weights by decide +kernel]
        exact R334.endpoints_ok) (sorted_of_strict _ R334.strict)

theorem row335 : RowHistogram (V2K14MovingAffine02.part9[7]) := by
  let r := V2K14MovingAffine02.part9[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R335.groups R335.strict
  · rw [show r.sourceIndex = 366 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R335.tape R335.word (explicit_masks _) R335.groups
      R335.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R335.weights by decide +kernel]
        exact R335.endpoints_ok) (sorted_of_strict _ R335.strict)

theorem V2K14GroupRows041_covered : ∀ r ∈ V2K14MovingAffine02.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row328
  · exact row329
  · exact row330
  · exact row331
  · exact row332
  · exact row333
  · exact row334
  · exact row335

end DistinctCycleLengths.V2K14Moving.GroupChecks
