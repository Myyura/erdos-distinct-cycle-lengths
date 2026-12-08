module
public import DistinctCycleLengths.V2K14MovingAffine04
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0544
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0545
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0546
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0547
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0548
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0549
public import DistinctCycleLengths.V2K14GroupEvidence0550
public import DistinctCycleLengths.V2K14GroupEvidence0551
public import DistinctCycleLengths.V2K14Shape32

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row544 : RowHistogram (V2K14MovingAffine04.part4[0]) := by
  let r := V2K14MovingAffine04.part4[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R544.groups R544.strict
  · rw [show r.sourceIndex = 575 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R544.tape R544.word (explicit_masks _) R544.groups
      R544.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R544.weights by decide +kernel]
        exact R544.endpoints_ok) (sorted_of_strict _ R544.strict)

theorem row545 : RowHistogram (V2K14MovingAffine04.part4[1]) := by
  let r := V2K14MovingAffine04.part4[1]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R545.groups R545.strict
  · rw [show r.sourceIndex = 576 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R545.tape R545.word (explicit_masks _) R545.groups
      R545.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R545.weights by decide +kernel]
        exact R545.endpoints_ok) (sorted_of_strict _ R545.strict)

theorem row546 : RowHistogram (V2K14MovingAffine04.part4[2]) := by
  let r := V2K14MovingAffine04.part4[2]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R546.groups R546.strict
  · rw [show r.sourceIndex = 577 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R546.tape R546.word (explicit_masks _) R546.groups
      R546.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R546.weights by decide +kernel]
        exact R546.endpoints_ok) (sorted_of_strict _ R546.strict)

theorem row547 : RowHistogram (V2K14MovingAffine04.part4[3]) := by
  let r := V2K14MovingAffine04.part4[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R547.groups R547.strict
  · rw [show r.sourceIndex = 578 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R547.tape R547.word (explicit_masks _) R547.groups
      R547.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R547.weights by decide +kernel]
        exact R547.endpoints_ok) (sorted_of_strict _ R547.strict)

theorem row548 : RowHistogram (V2K14MovingAffine04.part4[4]) := by
  let r := V2K14MovingAffine04.part4[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R548.groups R548.strict
  · rw [show r.sourceIndex = 579 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R548.tape R548.word (explicit_masks _) R548.groups
      R548.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R548.weights by decide +kernel]
        exact R548.endpoints_ok) (sorted_of_strict _ R548.strict)

theorem row549 : RowHistogram (V2K14MovingAffine04.part4[5]) := by
  let r := V2K14MovingAffine04.part4[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R549.groups R549.strict
  · rw [show r.sourceIndex = 580 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R549.tape R549.word (explicit_masks _) R549.groups
      R549.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R549.weights by decide +kernel]
        exact R549.endpoints_ok) (sorted_of_strict _ R549.strict)

theorem row550 : RowHistogram (V2K14MovingAffine04.part4[6]) := by
  let r := V2K14MovingAffine04.part4[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R550.groups R550.strict
  · rw [show r.sourceIndex = 581 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R550.tape R550.word (explicit_masks _) R550.groups
      R550.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R550.weights by decide +kernel]
        exact R550.endpoints_ok) (sorted_of_strict _ R550.strict)

theorem row551 : RowHistogram (V2K14MovingAffine04.part4[7]) := by
  let r := V2K14MovingAffine04.part4[7]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R551.groups R551.strict
  · rw [show r.sourceIndex = 582 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R551.tape R551.word (explicit_masks _) R551.groups
      R551.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R551.weights by decide +kernel]
        exact R551.endpoints_ok) (sorted_of_strict _ R551.strict)

theorem V2K14GroupRows068_covered : ∀ r ∈ V2K14MovingAffine04.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row544
  · exact row545
  · exact row546
  · exact row547
  · exact row548
  · exact row549
  · exact row550
  · exact row551

end DistinctCycleLengths.V2K14Moving.GroupChecks
