module
public import DistinctCycleLengths.V2K14MovingAffine04
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0568
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0569
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0570
public import DistinctCycleLengths.V2K14GroupEvidence0571
public import DistinctCycleLengths.V2K14Shape10
public import DistinctCycleLengths.V2K14GroupEvidence0572
public import DistinctCycleLengths.V2K14GroupEvidence0573
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence0574
public import DistinctCycleLengths.V2K14Shape13
public import DistinctCycleLengths.V2K14GroupEvidence0575

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row568 : RowHistogram (V2K14MovingAffine04.part7[0]) := by
  let r := V2K14MovingAffine04.part7[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R568.groups R568.strict
  · rw [show r.sourceIndex = 599 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R568.tape R568.word (explicit_masks _) R568.groups
      R568.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R568.weights by decide +kernel]
        exact R568.endpoints_ok) (sorted_of_strict _ R568.strict)

theorem row569 : RowHistogram (V2K14MovingAffine04.part7[1]) := by
  let r := V2K14MovingAffine04.part7[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R569.groups R569.strict
  · rw [show r.sourceIndex = 600 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R569.tape R569.word (explicit_masks _) R569.groups
      R569.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R569.weights by decide +kernel]
        exact R569.endpoints_ok) (sorted_of_strict _ R569.strict)

theorem row570 : RowHistogram (V2K14MovingAffine04.part7[2]) := by
  let r := V2K14MovingAffine04.part7[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R570.groups R570.strict
  · rw [show r.sourceIndex = 601 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R570.tape R570.word (explicit_masks _) R570.groups
      R570.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R570.weights by decide +kernel]
        exact R570.endpoints_ok) (sorted_of_strict _ R570.strict)

theorem row571 : RowHistogram (V2K14MovingAffine04.part7[3]) := by
  let r := V2K14MovingAffine04.part7[3]
  let s := Spectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R571.groups R571.strict
  · rw [show r.sourceIndex = 602 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R571.tape R571.word (explicit_masks _) R571.groups
      R571.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R571.weights by decide +kernel]
        exact R571.endpoints_ok) (sorted_of_strict _ R571.strict)

theorem row572 : RowHistogram (V2K14MovingAffine04.part7[4]) := by
  let r := V2K14MovingAffine04.part7[4]
  let s := Spectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R572.groups R572.strict
  · rw [show r.sourceIndex = 603 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R572.tape R572.word (explicit_masks _) R572.groups
      R572.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R572.weights by decide +kernel]
        exact R572.endpoints_ok) (sorted_of_strict _ R572.strict)

theorem row573 : RowHistogram (V2K14MovingAffine04.part7[5]) := by
  let r := V2K14MovingAffine04.part7[5]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R573.groups R573.strict
  · rw [show r.sourceIndex = 604 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R573.tape R573.word (explicit_masks _) R573.groups
      R573.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R573.weights by decide +kernel]
        exact R573.endpoints_ok) (sorted_of_strict _ R573.strict)

theorem row574 : RowHistogram (V2K14MovingAffine04.part7[6]) := by
  let r := V2K14MovingAffine04.part7[6]
  let s := Spectra.shape55
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R574.groups R574.strict
  · rw [show r.sourceIndex = 605 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R574.tape R574.word (explicit_masks _) R574.groups
      R574.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R574.weights by decide +kernel]
        exact R574.endpoints_ok) (sorted_of_strict _ R574.strict)

theorem row575 : RowHistogram (V2K14MovingAffine04.part7[7]) := by
  let r := V2K14MovingAffine04.part7[7]
  let s := Spectra.shape55
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R575.groups R575.strict
  · rw [show r.sourceIndex = 606 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R575.tape R575.word (explicit_masks _) R575.groups
      R575.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R575.weights by decide +kernel]
        exact R575.endpoints_ok) (sorted_of_strict _ R575.strict)

theorem V2K14GroupRows071_covered : ∀ r ∈ V2K14MovingAffine04.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row568
  · exact row569
  · exact row570
  · exact row571
  · exact row572
  · exact row573
  · exact row574
  · exact row575

end DistinctCycleLengths.V2K14Moving.GroupChecks
