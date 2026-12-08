module
public import DistinctCycleLengths.V2K14MovingAffine03
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0504
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0505
public import DistinctCycleLengths.V2K14GroupEvidence0506
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0507
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence0508
public import DistinctCycleLengths.V2K14GroupEvidence0509
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0510
public import DistinctCycleLengths.V2K14GroupEvidence0511
public import DistinctCycleLengths.V2K14Shape32

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row504 : RowHistogram (V2K14MovingAffine03.part15[0]) := by
  let r := V2K14MovingAffine03.part15[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R504.groups R504.strict
  · rw [show r.sourceIndex = 535 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R504.tape R504.word (explicit_masks _) R504.groups
      R504.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R504.weights by decide +kernel]
        exact R504.endpoints_ok) (sorted_of_strict _ R504.strict)

theorem row505 : RowHistogram (V2K14MovingAffine03.part15[1]) := by
  let r := V2K14MovingAffine03.part15[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R505.groups R505.strict
  · rw [show r.sourceIndex = 536 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R505.tape R505.word (explicit_masks _) R505.groups
      R505.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R505.weights by decide +kernel]
        exact R505.endpoints_ok) (sorted_of_strict _ R505.strict)

theorem row506 : RowHistogram (V2K14MovingAffine03.part15[2]) := by
  let r := V2K14MovingAffine03.part15[2]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R506.groups R506.strict
  · rw [show r.sourceIndex = 537 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R506.tape R506.word (explicit_masks _) R506.groups
      R506.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R506.weights by decide +kernel]
        exact R506.endpoints_ok) (sorted_of_strict _ R506.strict)

theorem row507 : RowHistogram (V2K14MovingAffine03.part15[3]) := by
  let r := V2K14MovingAffine03.part15[3]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R507.groups R507.strict
  · rw [show r.sourceIndex = 538 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R507.tape R507.word (explicit_masks _) R507.groups
      R507.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R507.weights by decide +kernel]
        exact R507.endpoints_ok) (sorted_of_strict _ R507.strict)

theorem row508 : RowHistogram (V2K14MovingAffine03.part15[4]) := by
  let r := V2K14MovingAffine03.part15[4]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R508.groups R508.strict
  · rw [show r.sourceIndex = 539 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R508.tape R508.word (explicit_masks _) R508.groups
      R508.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R508.weights by decide +kernel]
        exact R508.endpoints_ok) (sorted_of_strict _ R508.strict)

theorem row509 : RowHistogram (V2K14MovingAffine03.part15[5]) := by
  let r := V2K14MovingAffine03.part15[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R509.groups R509.strict
  · rw [show r.sourceIndex = 540 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R509.tape R509.word (explicit_masks _) R509.groups
      R509.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R509.weights by decide +kernel]
        exact R509.endpoints_ok) (sorted_of_strict _ R509.strict)

theorem row510 : RowHistogram (V2K14MovingAffine03.part15[6]) := by
  let r := V2K14MovingAffine03.part15[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R510.groups R510.strict
  · rw [show r.sourceIndex = 541 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R510.tape R510.word (explicit_masks _) R510.groups
      R510.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R510.weights by decide +kernel]
        exact R510.endpoints_ok) (sorted_of_strict _ R510.strict)

theorem row511 : RowHistogram (V2K14MovingAffine03.part15[7]) := by
  let r := V2K14MovingAffine03.part15[7]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R511.groups R511.strict
  · rw [show r.sourceIndex = 542 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R511.tape R511.word (explicit_masks _) R511.groups
      R511.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R511.weights by decide +kernel]
        exact R511.endpoints_ok) (sorted_of_strict _ R511.strict)

theorem V2K14GroupRows063_covered : ∀ r ∈ V2K14MovingAffine03.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row504
  · exact row505
  · exact row506
  · exact row507
  · exact row508
  · exact row509
  · exact row510
  · exact row511

end DistinctCycleLengths.V2K14Moving.GroupChecks
