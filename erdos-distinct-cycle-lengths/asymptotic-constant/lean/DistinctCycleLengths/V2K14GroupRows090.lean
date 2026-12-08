module
public import DistinctCycleLengths.V2K14MovingAffine05
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0720
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0721
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0722
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0723
public import DistinctCycleLengths.V2K14GroupEvidence0724
public import DistinctCycleLengths.V2K14GroupEvidence0725
public import DistinctCycleLengths.V2K14GroupEvidence0726
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence0727
public import DistinctCycleLengths.V2K14Shape10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row720 : RowHistogram (V2K14MovingAffine05.part10[0]) := by
  let r := V2K14MovingAffine05.part10[0]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R720.groups R720.strict
  · rw [show r.sourceIndex = 751 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R720.tape R720.word (explicit_masks _) R720.groups
      R720.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R720.weights by decide +kernel]
        exact R720.endpoints_ok) (sorted_of_strict _ R720.strict)

theorem row721 : RowHistogram (V2K14MovingAffine05.part10[1]) := by
  let r := V2K14MovingAffine05.part10[1]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R721.groups R721.strict
  · rw [show r.sourceIndex = 752 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R721.tape R721.word (explicit_masks _) R721.groups
      R721.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R721.weights by decide +kernel]
        exact R721.endpoints_ok) (sorted_of_strict _ R721.strict)

theorem row722 : RowHistogram (V2K14MovingAffine05.part10[2]) := by
  let r := V2K14MovingAffine05.part10[2]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R722.groups R722.strict
  · rw [show r.sourceIndex = 753 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R722.tape R722.word (explicit_masks _) R722.groups
      R722.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R722.weights by decide +kernel]
        exact R722.endpoints_ok) (sorted_of_strict _ R722.strict)

theorem row723 : RowHistogram (V2K14MovingAffine05.part10[3]) := by
  let r := V2K14MovingAffine05.part10[3]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R723.groups R723.strict
  · rw [show r.sourceIndex = 754 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R723.tape R723.word (explicit_masks _) R723.groups
      R723.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R723.weights by decide +kernel]
        exact R723.endpoints_ok) (sorted_of_strict _ R723.strict)

theorem row724 : RowHistogram (V2K14MovingAffine05.part10[4]) := by
  let r := V2K14MovingAffine05.part10[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R724.groups R724.strict
  · rw [show r.sourceIndex = 755 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R724.tape R724.word (explicit_masks _) R724.groups
      R724.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R724.weights by decide +kernel]
        exact R724.endpoints_ok) (sorted_of_strict _ R724.strict)

theorem row725 : RowHistogram (V2K14MovingAffine05.part10[5]) := by
  let r := V2K14MovingAffine05.part10[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R725.groups R725.strict
  · rw [show r.sourceIndex = 756 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R725.tape R725.word (explicit_masks _) R725.groups
      R725.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R725.weights by decide +kernel]
        exact R725.endpoints_ok) (sorted_of_strict _ R725.strict)

theorem row726 : RowHistogram (V2K14MovingAffine05.part10[6]) := by
  let r := V2K14MovingAffine05.part10[6]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R726.groups R726.strict
  · rw [show r.sourceIndex = 757 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R726.tape R726.word (explicit_masks _) R726.groups
      R726.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R726.weights by decide +kernel]
        exact R726.endpoints_ok) (sorted_of_strict _ R726.strict)

theorem row727 : RowHistogram (V2K14MovingAffine05.part10[7]) := by
  let r := V2K14MovingAffine05.part10[7]
  let s := Spectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R727.groups R727.strict
  · rw [show r.sourceIndex = 758 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R727.tape R727.word (explicit_masks _) R727.groups
      R727.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R727.weights by decide +kernel]
        exact R727.endpoints_ok) (sorted_of_strict _ R727.strict)

theorem V2K14GroupRows090_covered : ∀ r ∈ V2K14MovingAffine05.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row720
  · exact row721
  · exact row722
  · exact row723
  · exact row724
  · exact row725
  · exact row726
  · exact row727

end DistinctCycleLengths.V2K14Moving.GroupChecks
