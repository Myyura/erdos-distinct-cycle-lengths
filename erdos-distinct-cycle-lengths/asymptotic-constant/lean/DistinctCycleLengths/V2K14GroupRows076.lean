module
public import DistinctCycleLengths.V2K14MovingAffine04
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0608
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0609
public import DistinctCycleLengths.V2K14Shape11
public import DistinctCycleLengths.V2K14GroupEvidence0610
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0611
public import DistinctCycleLengths.V2K14GroupEvidence0612
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0613
public import DistinctCycleLengths.V2K14GroupEvidence0614
public import DistinctCycleLengths.V2K14GroupEvidence0615
public import DistinctCycleLengths.V2K14Shape17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row608 : RowHistogram (V2K14MovingAffine04.part12[0]) := by
  let r := V2K14MovingAffine04.part12[0]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R608.groups R608.strict
  · rw [show r.sourceIndex = 639 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R608.tape R608.word (explicit_masks _) R608.groups
      R608.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R608.weights by decide +kernel]
        exact R608.endpoints_ok) (sorted_of_strict _ R608.strict)

theorem row609 : RowHistogram (V2K14MovingAffine04.part12[1]) := by
  let r := V2K14MovingAffine04.part12[1]
  let s := Spectra.shape44
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R609.groups R609.strict
  · rw [show r.sourceIndex = 640 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R609.tape R609.word (explicit_masks _) R609.groups
      R609.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R609.weights by decide +kernel]
        exact R609.endpoints_ok) (sorted_of_strict _ R609.strict)

theorem row610 : RowHistogram (V2K14MovingAffine04.part12[2]) := by
  let r := V2K14MovingAffine04.part12[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R610.groups R610.strict
  · rw [show r.sourceIndex = 641 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R610.tape R610.word (explicit_masks _) R610.groups
      R610.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R610.weights by decide +kernel]
        exact R610.endpoints_ok) (sorted_of_strict _ R610.strict)

theorem row611 : RowHistogram (V2K14MovingAffine04.part12[3]) := by
  let r := V2K14MovingAffine04.part12[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R611.groups R611.strict
  · rw [show r.sourceIndex = 642 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R611.tape R611.word (explicit_masks _) R611.groups
      R611.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R611.weights by decide +kernel]
        exact R611.endpoints_ok) (sorted_of_strict _ R611.strict)

theorem row612 : RowHistogram (V2K14MovingAffine04.part12[4]) := by
  let r := V2K14MovingAffine04.part12[4]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R612.groups R612.strict
  · rw [show r.sourceIndex = 643 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R612.tape R612.word (explicit_masks _) R612.groups
      R612.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R612.weights by decide +kernel]
        exact R612.endpoints_ok) (sorted_of_strict _ R612.strict)

theorem row613 : RowHistogram (V2K14MovingAffine04.part12[5]) := by
  let r := V2K14MovingAffine04.part12[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R613.groups R613.strict
  · rw [show r.sourceIndex = 644 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R613.tape R613.word (explicit_masks _) R613.groups
      R613.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R613.weights by decide +kernel]
        exact R613.endpoints_ok) (sorted_of_strict _ R613.strict)

theorem row614 : RowHistogram (V2K14MovingAffine04.part12[6]) := by
  let r := V2K14MovingAffine04.part12[6]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R614.groups R614.strict
  · rw [show r.sourceIndex = 645 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R614.tape R614.word (explicit_masks _) R614.groups
      R614.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R614.weights by decide +kernel]
        exact R614.endpoints_ok) (sorted_of_strict _ R614.strict)

theorem row615 : RowHistogram (V2K14MovingAffine04.part12[7]) := by
  let r := V2K14MovingAffine04.part12[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R615.groups R615.strict
  · rw [show r.sourceIndex = 646 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R615.tape R615.word (explicit_masks _) R615.groups
      R615.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R615.weights by decide +kernel]
        exact R615.endpoints_ok) (sorted_of_strict _ R615.strict)

theorem V2K14GroupRows076_covered : ∀ r ∈ V2K14MovingAffine04.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row608
  · exact row609
  · exact row610
  · exact row611
  · exact row612
  · exact row613
  · exact row614
  · exact row615

end DistinctCycleLengths.V2K14Moving.GroupChecks
