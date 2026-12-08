module
public import DistinctCycleLengths.V2K14MovingAffine04
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0536
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0537
public import DistinctCycleLengths.V2K14GroupEvidence0538
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0539
public import DistinctCycleLengths.V2K14GroupEvidence0540
public import DistinctCycleLengths.V2K14GroupEvidence0541
public import DistinctCycleLengths.V2K14GroupEvidence0542
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0543
public import DistinctCycleLengths.V2K14Shape21

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row536 : RowHistogram (V2K14MovingAffine04.part3[0]) := by
  let r := V2K14MovingAffine04.part3[0]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R536.groups R536.strict
  · rw [show r.sourceIndex = 567 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R536.tape R536.word (explicit_masks _) R536.groups
      R536.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R536.weights by decide +kernel]
        exact R536.endpoints_ok) (sorted_of_strict _ R536.strict)

theorem row537 : RowHistogram (V2K14MovingAffine04.part3[1]) := by
  let r := V2K14MovingAffine04.part3[1]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R537.groups R537.strict
  · rw [show r.sourceIndex = 568 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R537.tape R537.word (explicit_masks _) R537.groups
      R537.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R537.weights by decide +kernel]
        exact R537.endpoints_ok) (sorted_of_strict _ R537.strict)

theorem row538 : RowHistogram (V2K14MovingAffine04.part3[2]) := by
  let r := V2K14MovingAffine04.part3[2]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R538.groups R538.strict
  · rw [show r.sourceIndex = 569 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R538.tape R538.word (explicit_masks _) R538.groups
      R538.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R538.weights by decide +kernel]
        exact R538.endpoints_ok) (sorted_of_strict _ R538.strict)

theorem row539 : RowHistogram (V2K14MovingAffine04.part3[3]) := by
  let r := V2K14MovingAffine04.part3[3]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R539.groups R539.strict
  · rw [show r.sourceIndex = 570 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R539.tape R539.word (explicit_masks _) R539.groups
      R539.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R539.weights by decide +kernel]
        exact R539.endpoints_ok) (sorted_of_strict _ R539.strict)

theorem row540 : RowHistogram (V2K14MovingAffine04.part3[4]) := by
  let r := V2K14MovingAffine04.part3[4]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R540.groups R540.strict
  · rw [show r.sourceIndex = 571 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R540.tape R540.word (explicit_masks _) R540.groups
      R540.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R540.weights by decide +kernel]
        exact R540.endpoints_ok) (sorted_of_strict _ R540.strict)

theorem row541 : RowHistogram (V2K14MovingAffine04.part3[5]) := by
  let r := V2K14MovingAffine04.part3[5]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R541.groups R541.strict
  · rw [show r.sourceIndex = 572 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R541.tape R541.word (explicit_masks _) R541.groups
      R541.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R541.weights by decide +kernel]
        exact R541.endpoints_ok) (sorted_of_strict _ R541.strict)

theorem row542 : RowHistogram (V2K14MovingAffine04.part3[6]) := by
  let r := V2K14MovingAffine04.part3[6]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R542.groups R542.strict
  · rw [show r.sourceIndex = 573 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R542.tape R542.word (explicit_masks _) R542.groups
      R542.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R542.weights by decide +kernel]
        exact R542.endpoints_ok) (sorted_of_strict _ R542.strict)

theorem row543 : RowHistogram (V2K14MovingAffine04.part3[7]) := by
  let r := V2K14MovingAffine04.part3[7]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R543.groups R543.strict
  · rw [show r.sourceIndex = 574 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R543.tape R543.word (explicit_masks _) R543.groups
      R543.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R543.weights by decide +kernel]
        exact R543.endpoints_ok) (sorted_of_strict _ R543.strict)

theorem V2K14GroupRows067_covered : ∀ r ∈ V2K14MovingAffine04.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row536
  · exact row537
  · exact row538
  · exact row539
  · exact row540
  · exact row541
  · exact row542
  · exact row543

end DistinctCycleLengths.V2K14Moving.GroupChecks
