module
public import DistinctCycleLengths.V2K14MovingAffine05
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0704
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0705
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence0706
public import DistinctCycleLengths.V2K14GroupEvidence0707
public import DistinctCycleLengths.V2K14GroupEvidence0708
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0709
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0710
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0711

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row704 : RowHistogram (V2K14MovingAffine05.part8[0]) := by
  let r := V2K14MovingAffine05.part8[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R704.groups R704.strict
  · rw [show r.sourceIndex = 735 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R704.tape R704.word (explicit_masks _) R704.groups
      R704.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R704.weights by decide +kernel]
        exact R704.endpoints_ok) (sorted_of_strict _ R704.strict)

theorem row705 : RowHistogram (V2K14MovingAffine05.part8[1]) := by
  let r := V2K14MovingAffine05.part8[1]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R705.groups R705.strict
  · rw [show r.sourceIndex = 736 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R705.tape R705.word (explicit_masks _) R705.groups
      R705.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R705.weights by decide +kernel]
        exact R705.endpoints_ok) (sorted_of_strict _ R705.strict)

theorem row706 : RowHistogram (V2K14MovingAffine05.part8[2]) := by
  let r := V2K14MovingAffine05.part8[2]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R706.groups R706.strict
  · rw [show r.sourceIndex = 737 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R706.tape R706.word (explicit_masks _) R706.groups
      R706.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R706.weights by decide +kernel]
        exact R706.endpoints_ok) (sorted_of_strict _ R706.strict)

theorem row707 : RowHistogram (V2K14MovingAffine05.part8[3]) := by
  let r := V2K14MovingAffine05.part8[3]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R707.groups R707.strict
  · rw [show r.sourceIndex = 738 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R707.tape R707.word (explicit_masks _) R707.groups
      R707.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R707.weights by decide +kernel]
        exact R707.endpoints_ok) (sorted_of_strict _ R707.strict)

theorem row708 : RowHistogram (V2K14MovingAffine05.part8[4]) := by
  let r := V2K14MovingAffine05.part8[4]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R708.groups R708.strict
  · rw [show r.sourceIndex = 739 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R708.tape R708.word (explicit_masks _) R708.groups
      R708.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R708.weights by decide +kernel]
        exact R708.endpoints_ok) (sorted_of_strict _ R708.strict)

theorem row709 : RowHistogram (V2K14MovingAffine05.part8[5]) := by
  let r := V2K14MovingAffine05.part8[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R709.groups R709.strict
  · rw [show r.sourceIndex = 740 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R709.tape R709.word (explicit_masks _) R709.groups
      R709.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R709.weights by decide +kernel]
        exact R709.endpoints_ok) (sorted_of_strict _ R709.strict)

theorem row710 : RowHistogram (V2K14MovingAffine05.part8[6]) := by
  let r := V2K14MovingAffine05.part8[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R710.groups R710.strict
  · rw [show r.sourceIndex = 741 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R710.tape R710.word (explicit_masks _) R710.groups
      R710.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R710.weights by decide +kernel]
        exact R710.endpoints_ok) (sorted_of_strict _ R710.strict)

theorem row711 : RowHistogram (V2K14MovingAffine05.part8[7]) := by
  let r := V2K14MovingAffine05.part8[7]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R711.groups R711.strict
  · rw [show r.sourceIndex = 742 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R711.tape R711.word (explicit_masks _) R711.groups
      R711.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R711.weights by decide +kernel]
        exact R711.endpoints_ok) (sorted_of_strict _ R711.strict)

theorem V2K14GroupRows088_covered : ∀ r ∈ V2K14MovingAffine05.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row704
  · exact row705
  · exact row706
  · exact row707
  · exact row708
  · exact row709
  · exact row710
  · exact row711

end DistinctCycleLengths.V2K14Moving.GroupChecks
