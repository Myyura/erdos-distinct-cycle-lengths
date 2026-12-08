module
public import DistinctCycleLengths.V2K14MovingAffine03
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0496
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence0497
public import DistinctCycleLengths.V2K14GroupEvidence0498
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0499
public import DistinctCycleLengths.V2K14GroupEvidence0500
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0501
public import DistinctCycleLengths.V2K14GroupEvidence0502
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0503

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row496 : RowHistogram (V2K14MovingAffine03.part14[0]) := by
  let r := V2K14MovingAffine03.part14[0]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R496.groups R496.strict
  · rw [show r.sourceIndex = 527 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R496.tape R496.word (explicit_masks _) R496.groups
      R496.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R496.weights by decide +kernel]
        exact R496.endpoints_ok) (sorted_of_strict _ R496.strict)

theorem row497 : RowHistogram (V2K14MovingAffine03.part14[1]) := by
  let r := V2K14MovingAffine03.part14[1]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R497.groups R497.strict
  · rw [show r.sourceIndex = 528 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R497.tape R497.word (explicit_masks _) R497.groups
      R497.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R497.weights by decide +kernel]
        exact R497.endpoints_ok) (sorted_of_strict _ R497.strict)

theorem row498 : RowHistogram (V2K14MovingAffine03.part14[2]) := by
  let r := V2K14MovingAffine03.part14[2]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R498.groups R498.strict
  · rw [show r.sourceIndex = 529 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R498.tape R498.word (explicit_masks _) R498.groups
      R498.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R498.weights by decide +kernel]
        exact R498.endpoints_ok) (sorted_of_strict _ R498.strict)

theorem row499 : RowHistogram (V2K14MovingAffine03.part14[3]) := by
  let r := V2K14MovingAffine03.part14[3]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R499.groups R499.strict
  · rw [show r.sourceIndex = 530 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R499.tape R499.word (explicit_masks _) R499.groups
      R499.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R499.weights by decide +kernel]
        exact R499.endpoints_ok) (sorted_of_strict _ R499.strict)

theorem row500 : RowHistogram (V2K14MovingAffine03.part14[4]) := by
  let r := V2K14MovingAffine03.part14[4]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R500.groups R500.strict
  · rw [show r.sourceIndex = 531 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R500.tape R500.word (explicit_masks _) R500.groups
      R500.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R500.weights by decide +kernel]
        exact R500.endpoints_ok) (sorted_of_strict _ R500.strict)

theorem row501 : RowHistogram (V2K14MovingAffine03.part14[5]) := by
  let r := V2K14MovingAffine03.part14[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R501.groups R501.strict
  · rw [show r.sourceIndex = 532 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R501.tape R501.word (explicit_masks _) R501.groups
      R501.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R501.weights by decide +kernel]
        exact R501.endpoints_ok) (sorted_of_strict _ R501.strict)

theorem row502 : RowHistogram (V2K14MovingAffine03.part14[6]) := by
  let r := V2K14MovingAffine03.part14[6]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R502.groups R502.strict
  · rw [show r.sourceIndex = 533 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R502.tape R502.word (explicit_masks _) R502.groups
      R502.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R502.weights by decide +kernel]
        exact R502.endpoints_ok) (sorted_of_strict _ R502.strict)

theorem row503 : RowHistogram (V2K14MovingAffine03.part14[7]) := by
  let r := V2K14MovingAffine03.part14[7]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R503.groups R503.strict
  · rw [show r.sourceIndex = 534 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R503.tape R503.word (explicit_masks _) R503.groups
      R503.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R503.weights by decide +kernel]
        exact R503.endpoints_ok) (sorted_of_strict _ R503.strict)

theorem V2K14GroupRows062_covered : ∀ r ∈ V2K14MovingAffine03.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row496
  · exact row497
  · exact row498
  · exact row499
  · exact row500
  · exact row501
  · exact row502
  · exact row503

end DistinctCycleLengths.V2K14Moving.GroupChecks
