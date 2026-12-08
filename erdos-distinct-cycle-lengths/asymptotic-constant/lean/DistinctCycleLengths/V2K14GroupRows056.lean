module
public import DistinctCycleLengths.V2K14MovingAffine03
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0448
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence0449
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0450
public import DistinctCycleLengths.V2K14GroupEvidence0451
public import DistinctCycleLengths.V2K14GroupEvidence0452
public import DistinctCycleLengths.V2K14GroupEvidence0453
public import DistinctCycleLengths.V2K14GroupEvidence0454
public import DistinctCycleLengths.V2K14GroupEvidence0455

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row448 : RowHistogram (V2K14MovingAffine03.part8[0]) := by
  let r := V2K14MovingAffine03.part8[0]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R448.groups R448.strict
  · rw [show r.sourceIndex = 479 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R448.tape R448.word (explicit_masks _) R448.groups
      R448.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R448.weights by decide +kernel]
        exact R448.endpoints_ok) (sorted_of_strict _ R448.strict)

theorem row449 : RowHistogram (V2K14MovingAffine03.part8[1]) := by
  let r := V2K14MovingAffine03.part8[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R449.groups R449.strict
  · rw [show r.sourceIndex = 480 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R449.tape R449.word (explicit_masks _) R449.groups
      R449.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R449.weights by decide +kernel]
        exact R449.endpoints_ok) (sorted_of_strict _ R449.strict)

theorem row450 : RowHistogram (V2K14MovingAffine03.part8[2]) := by
  let r := V2K14MovingAffine03.part8[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R450.groups R450.strict
  · rw [show r.sourceIndex = 481 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R450.tape R450.word (explicit_masks _) R450.groups
      R450.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R450.weights by decide +kernel]
        exact R450.endpoints_ok) (sorted_of_strict _ R450.strict)

theorem row451 : RowHistogram (V2K14MovingAffine03.part8[3]) := by
  let r := V2K14MovingAffine03.part8[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R451.groups R451.strict
  · rw [show r.sourceIndex = 482 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R451.tape R451.word (explicit_masks _) R451.groups
      R451.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R451.weights by decide +kernel]
        exact R451.endpoints_ok) (sorted_of_strict _ R451.strict)

theorem row452 : RowHistogram (V2K14MovingAffine03.part8[4]) := by
  let r := V2K14MovingAffine03.part8[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R452.groups R452.strict
  · rw [show r.sourceIndex = 483 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R452.tape R452.word (explicit_masks _) R452.groups
      R452.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R452.weights by decide +kernel]
        exact R452.endpoints_ok) (sorted_of_strict _ R452.strict)

theorem row453 : RowHistogram (V2K14MovingAffine03.part8[5]) := by
  let r := V2K14MovingAffine03.part8[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R453.groups R453.strict
  · rw [show r.sourceIndex = 484 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R453.tape R453.word (explicit_masks _) R453.groups
      R453.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R453.weights by decide +kernel]
        exact R453.endpoints_ok) (sorted_of_strict _ R453.strict)

theorem row454 : RowHistogram (V2K14MovingAffine03.part8[6]) := by
  let r := V2K14MovingAffine03.part8[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R454.groups R454.strict
  · rw [show r.sourceIndex = 485 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R454.tape R454.word (explicit_masks _) R454.groups
      R454.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R454.weights by decide +kernel]
        exact R454.endpoints_ok) (sorted_of_strict _ R454.strict)

theorem row455 : RowHistogram (V2K14MovingAffine03.part8[7]) := by
  let r := V2K14MovingAffine03.part8[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R455.groups R455.strict
  · rw [show r.sourceIndex = 486 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R455.tape R455.word (explicit_masks _) R455.groups
      R455.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R455.weights by decide +kernel]
        exact R455.endpoints_ok) (sorted_of_strict _ R455.strict)

theorem V2K14GroupRows056_covered : ∀ r ∈ V2K14MovingAffine03.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row448
  · exact row449
  · exact row450
  · exact row451
  · exact row452
  · exact row453
  · exact row454
  · exact row455

end DistinctCycleLengths.V2K14Moving.GroupChecks
