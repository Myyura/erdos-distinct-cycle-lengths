module
public import DistinctCycleLengths.V2K14MovingAffine04
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0624
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0625
public import DistinctCycleLengths.V2K14GroupEvidence0626
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0627
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0628
public import DistinctCycleLengths.V2K14GroupEvidence0629
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0630
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0631

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row624 : RowHistogram (V2K14MovingAffine04.part14[0]) := by
  let r := V2K14MovingAffine04.part14[0]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R624.groups R624.strict
  · rw [show r.sourceIndex = 655 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R624.tape R624.word (explicit_masks _) R624.groups
      R624.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R624.weights by decide +kernel]
        exact R624.endpoints_ok) (sorted_of_strict _ R624.strict)

theorem row625 : RowHistogram (V2K14MovingAffine04.part14[1]) := by
  let r := V2K14MovingAffine04.part14[1]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R625.groups R625.strict
  · rw [show r.sourceIndex = 656 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R625.tape R625.word (explicit_masks _) R625.groups
      R625.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R625.weights by decide +kernel]
        exact R625.endpoints_ok) (sorted_of_strict _ R625.strict)

theorem row626 : RowHistogram (V2K14MovingAffine04.part14[2]) := by
  let r := V2K14MovingAffine04.part14[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R626.groups R626.strict
  · rw [show r.sourceIndex = 657 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R626.tape R626.word (explicit_masks _) R626.groups
      R626.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R626.weights by decide +kernel]
        exact R626.endpoints_ok) (sorted_of_strict _ R626.strict)

theorem row627 : RowHistogram (V2K14MovingAffine04.part14[3]) := by
  let r := V2K14MovingAffine04.part14[3]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R627.groups R627.strict
  · rw [show r.sourceIndex = 658 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R627.tape R627.word (explicit_masks _) R627.groups
      R627.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R627.weights by decide +kernel]
        exact R627.endpoints_ok) (sorted_of_strict _ R627.strict)

theorem row628 : RowHistogram (V2K14MovingAffine04.part14[4]) := by
  let r := V2K14MovingAffine04.part14[4]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R628.groups R628.strict
  · rw [show r.sourceIndex = 659 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R628.tape R628.word (explicit_masks _) R628.groups
      R628.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R628.weights by decide +kernel]
        exact R628.endpoints_ok) (sorted_of_strict _ R628.strict)

theorem row629 : RowHistogram (V2K14MovingAffine04.part14[5]) := by
  let r := V2K14MovingAffine04.part14[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R629.groups R629.strict
  · rw [show r.sourceIndex = 660 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R629.tape R629.word (explicit_masks _) R629.groups
      R629.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R629.weights by decide +kernel]
        exact R629.endpoints_ok) (sorted_of_strict _ R629.strict)

theorem row630 : RowHistogram (V2K14MovingAffine04.part14[6]) := by
  let r := V2K14MovingAffine04.part14[6]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R630.groups R630.strict
  · rw [show r.sourceIndex = 661 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R630.tape R630.word (explicit_masks _) R630.groups
      R630.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R630.weights by decide +kernel]
        exact R630.endpoints_ok) (sorted_of_strict _ R630.strict)

theorem row631 : RowHistogram (V2K14MovingAffine04.part14[7]) := by
  let r := V2K14MovingAffine04.part14[7]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R631.groups R631.strict
  · rw [show r.sourceIndex = 662 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R631.tape R631.word (explicit_masks _) R631.groups
      R631.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R631.weights by decide +kernel]
        exact R631.endpoints_ok) (sorted_of_strict _ R631.strict)

theorem V2K14GroupRows078_covered : ∀ r ∈ V2K14MovingAffine04.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row624
  · exact row625
  · exact row626
  · exact row627
  · exact row628
  · exact row629
  · exact row630
  · exact row631

end DistinctCycleLengths.V2K14Moving.GroupChecks
