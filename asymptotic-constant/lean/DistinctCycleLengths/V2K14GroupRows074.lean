module
public import DistinctCycleLengths.V2K14MovingAffine04
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0592
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0593
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0594
public import DistinctCycleLengths.V2K14GroupEvidence0595
public import DistinctCycleLengths.V2K14Shape10
public import DistinctCycleLengths.V2K14GroupEvidence0596
public import DistinctCycleLengths.V2K14GroupEvidence0597
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0598
public import DistinctCycleLengths.V2K14GroupEvidence0599
public import DistinctCycleLengths.V2K14Shape01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row592 : RowHistogram (V2K14MovingAffine04.part10[0]) := by
  let r := V2K14MovingAffine04.part10[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R592.groups R592.strict
  · rw [show r.sourceIndex = 623 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R592.tape R592.word (explicit_masks _) R592.groups
      R592.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R592.weights by decide +kernel]
        exact R592.endpoints_ok) (sorted_of_strict _ R592.strict)

theorem row593 : RowHistogram (V2K14MovingAffine04.part10[1]) := by
  let r := V2K14MovingAffine04.part10[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R593.groups R593.strict
  · rw [show r.sourceIndex = 624 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R593.tape R593.word (explicit_masks _) R593.groups
      R593.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R593.weights by decide +kernel]
        exact R593.endpoints_ok) (sorted_of_strict _ R593.strict)

theorem row594 : RowHistogram (V2K14MovingAffine04.part10[2]) := by
  let r := V2K14MovingAffine04.part10[2]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R594.groups R594.strict
  · rw [show r.sourceIndex = 625 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R594.tape R594.word (explicit_masks _) R594.groups
      R594.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R594.weights by decide +kernel]
        exact R594.endpoints_ok) (sorted_of_strict _ R594.strict)

theorem row595 : RowHistogram (V2K14MovingAffine04.part10[3]) := by
  let r := V2K14MovingAffine04.part10[3]
  let s := Spectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R595.groups R595.strict
  · rw [show r.sourceIndex = 626 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R595.tape R595.word (explicit_masks _) R595.groups
      R595.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R595.weights by decide +kernel]
        exact R595.endpoints_ok) (sorted_of_strict _ R595.strict)

theorem row596 : RowHistogram (V2K14MovingAffine04.part10[4]) := by
  let r := V2K14MovingAffine04.part10[4]
  let s := Spectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R596.groups R596.strict
  · rw [show r.sourceIndex = 627 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R596.tape R596.word (explicit_masks _) R596.groups
      R596.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R596.weights by decide +kernel]
        exact R596.endpoints_ok) (sorted_of_strict _ R596.strict)

theorem row597 : RowHistogram (V2K14MovingAffine04.part10[5]) := by
  let r := V2K14MovingAffine04.part10[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R597.groups R597.strict
  · rw [show r.sourceIndex = 628 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R597.tape R597.word (explicit_masks _) R597.groups
      R597.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R597.weights by decide +kernel]
        exact R597.endpoints_ok) (sorted_of_strict _ R597.strict)

theorem row598 : RowHistogram (V2K14MovingAffine04.part10[6]) := by
  let r := V2K14MovingAffine04.part10[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R598.groups R598.strict
  · rw [show r.sourceIndex = 629 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R598.tape R598.word (explicit_masks _) R598.groups
      R598.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R598.weights by decide +kernel]
        exact R598.endpoints_ok) (sorted_of_strict _ R598.strict)

theorem row599 : RowHistogram (V2K14MovingAffine04.part10[7]) := by
  let r := V2K14MovingAffine04.part10[7]
  let s := Spectra.shape5
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R599.groups R599.strict
  · rw [show r.sourceIndex = 630 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R599.tape R599.word (explicit_masks _) R599.groups
      R599.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R599.weights by decide +kernel]
        exact R599.endpoints_ok) (sorted_of_strict _ R599.strict)

theorem V2K14GroupRows074_covered : ∀ r ∈ V2K14MovingAffine04.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row592
  · exact row593
  · exact row594
  · exact row595
  · exact row596
  · exact row597
  · exact row598
  · exact row599

end DistinctCycleLengths.V2K14Moving.GroupChecks
