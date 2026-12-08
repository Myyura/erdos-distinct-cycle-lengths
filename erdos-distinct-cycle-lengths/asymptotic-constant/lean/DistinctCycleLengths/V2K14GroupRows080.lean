module
public import DistinctCycleLengths.V2K14MovingAffine05
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0640
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence0641
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0642
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0643
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence0644
public import DistinctCycleLengths.V2K14GroupEvidence0645
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0646
public import DistinctCycleLengths.V2K14GroupEvidence0647

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row640 : RowHistogram (V2K14MovingAffine05.part0[0]) := by
  let r := V2K14MovingAffine05.part0[0]
  let s := Spectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R640.groups R640.strict
  · rw [show r.sourceIndex = 671 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R640.tape R640.word (explicit_masks _) R640.groups
      R640.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R640.weights by decide +kernel]
        exact R640.endpoints_ok) (sorted_of_strict _ R640.strict)

theorem row641 : RowHistogram (V2K14MovingAffine05.part0[1]) := by
  let r := V2K14MovingAffine05.part0[1]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R641.groups R641.strict
  · rw [show r.sourceIndex = 672 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R641.tape R641.word (explicit_masks _) R641.groups
      R641.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R641.weights by decide +kernel]
        exact R641.endpoints_ok) (sorted_of_strict _ R641.strict)

theorem row642 : RowHistogram (V2K14MovingAffine05.part0[2]) := by
  let r := V2K14MovingAffine05.part0[2]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R642.groups R642.strict
  · rw [show r.sourceIndex = 673 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R642.tape R642.word (explicit_masks _) R642.groups
      R642.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R642.weights by decide +kernel]
        exact R642.endpoints_ok) (sorted_of_strict _ R642.strict)

theorem row643 : RowHistogram (V2K14MovingAffine05.part0[3]) := by
  let r := V2K14MovingAffine05.part0[3]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R643.groups R643.strict
  · rw [show r.sourceIndex = 674 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R643.tape R643.word (explicit_masks _) R643.groups
      R643.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R643.weights by decide +kernel]
        exact R643.endpoints_ok) (sorted_of_strict _ R643.strict)

theorem row644 : RowHistogram (V2K14MovingAffine05.part0[4]) := by
  let r := V2K14MovingAffine05.part0[4]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R644.groups R644.strict
  · rw [show r.sourceIndex = 675 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R644.tape R644.word (explicit_masks _) R644.groups
      R644.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R644.weights by decide +kernel]
        exact R644.endpoints_ok) (sorted_of_strict _ R644.strict)

theorem row645 : RowHistogram (V2K14MovingAffine05.part0[5]) := by
  let r := V2K14MovingAffine05.part0[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R645.groups R645.strict
  · rw [show r.sourceIndex = 676 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R645.tape R645.word (explicit_masks _) R645.groups
      R645.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R645.weights by decide +kernel]
        exact R645.endpoints_ok) (sorted_of_strict _ R645.strict)

theorem row646 : RowHistogram (V2K14MovingAffine05.part0[6]) := by
  let r := V2K14MovingAffine05.part0[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R646.groups R646.strict
  · rw [show r.sourceIndex = 677 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R646.tape R646.word (explicit_masks _) R646.groups
      R646.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R646.weights by decide +kernel]
        exact R646.endpoints_ok) (sorted_of_strict _ R646.strict)

theorem row647 : RowHistogram (V2K14MovingAffine05.part0[7]) := by
  let r := V2K14MovingAffine05.part0[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R647.groups R647.strict
  · rw [show r.sourceIndex = 678 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R647.tape R647.word (explicit_masks _) R647.groups
      R647.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R647.weights by decide +kernel]
        exact R647.endpoints_ok) (sorted_of_strict _ R647.strict)

theorem V2K14GroupRows080_covered : ∀ r ∈ V2K14MovingAffine05.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row640
  · exact row641
  · exact row642
  · exact row643
  · exact row644
  · exact row645
  · exact row646
  · exact row647

end DistinctCycleLengths.V2K14Moving.GroupChecks
