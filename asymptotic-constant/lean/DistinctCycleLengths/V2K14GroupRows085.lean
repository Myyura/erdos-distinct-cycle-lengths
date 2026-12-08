module
public import DistinctCycleLengths.V2K14MovingAffine05
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0680
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0681
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0682
public import DistinctCycleLengths.V2K14GroupEvidence0683
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0684
public import DistinctCycleLengths.V2K14GroupEvidence0685
public import DistinctCycleLengths.V2K14Shape14
public import DistinctCycleLengths.V2K14GroupEvidence0686
public import DistinctCycleLengths.V2K14GroupEvidence0687
public import DistinctCycleLengths.V2K14Shape22

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row680 : RowHistogram (V2K14MovingAffine05.part5[0]) := by
  let r := V2K14MovingAffine05.part5[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R680.groups R680.strict
  · rw [show r.sourceIndex = 711 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R680.tape R680.word (explicit_masks _) R680.groups
      R680.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R680.weights by decide +kernel]
        exact R680.endpoints_ok) (sorted_of_strict _ R680.strict)

theorem row681 : RowHistogram (V2K14MovingAffine05.part5[1]) := by
  let r := V2K14MovingAffine05.part5[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R681.groups R681.strict
  · rw [show r.sourceIndex = 712 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R681.tape R681.word (explicit_masks _) R681.groups
      R681.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R681.weights by decide +kernel]
        exact R681.endpoints_ok) (sorted_of_strict _ R681.strict)

theorem row682 : RowHistogram (V2K14MovingAffine05.part5[2]) := by
  let r := V2K14MovingAffine05.part5[2]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R682.groups R682.strict
  · rw [show r.sourceIndex = 713 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R682.tape R682.word (explicit_masks _) R682.groups
      R682.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R682.weights by decide +kernel]
        exact R682.endpoints_ok) (sorted_of_strict _ R682.strict)

theorem row683 : RowHistogram (V2K14MovingAffine05.part5[3]) := by
  let r := V2K14MovingAffine05.part5[3]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R683.groups R683.strict
  · rw [show r.sourceIndex = 714 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R683.tape R683.word (explicit_masks _) R683.groups
      R683.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R683.weights by decide +kernel]
        exact R683.endpoints_ok) (sorted_of_strict _ R683.strict)

theorem row684 : RowHistogram (V2K14MovingAffine05.part5[4]) := by
  let r := V2K14MovingAffine05.part5[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R684.groups R684.strict
  · rw [show r.sourceIndex = 715 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R684.tape R684.word (explicit_masks _) R684.groups
      R684.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R684.weights by decide +kernel]
        exact R684.endpoints_ok) (sorted_of_strict _ R684.strict)

theorem row685 : RowHistogram (V2K14MovingAffine05.part5[5]) := by
  let r := V2K14MovingAffine05.part5[5]
  let s := Spectra.shape58
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R685.groups R685.strict
  · rw [show r.sourceIndex = 716 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R685.tape R685.word (explicit_masks _) R685.groups
      R685.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R685.weights by decide +kernel]
        exact R685.endpoints_ok) (sorted_of_strict _ R685.strict)

theorem row686 : RowHistogram (V2K14MovingAffine05.part5[6]) := by
  let r := V2K14MovingAffine05.part5[6]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R686.groups R686.strict
  · rw [show r.sourceIndex = 717 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R686.tape R686.word (explicit_masks _) R686.groups
      R686.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R686.weights by decide +kernel]
        exact R686.endpoints_ok) (sorted_of_strict _ R686.strict)

theorem row687 : RowHistogram (V2K14MovingAffine05.part5[7]) := by
  let r := V2K14MovingAffine05.part5[7]
  let s := Spectra.shape90
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R687.groups R687.strict
  · rw [show r.sourceIndex = 718 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R687.tape R687.word (explicit_masks _) R687.groups
      R687.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R687.weights by decide +kernel]
        exact R687.endpoints_ok) (sorted_of_strict _ R687.strict)

theorem V2K14GroupRows085_covered : ∀ r ∈ V2K14MovingAffine05.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row680
  · exact row681
  · exact row682
  · exact row683
  · exact row684
  · exact row685
  · exact row686
  · exact row687

end DistinctCycleLengths.V2K14Moving.GroupChecks
