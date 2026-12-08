module
public import DistinctCycleLengths.V2K14MovingAffine05
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0656
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0657
public import DistinctCycleLengths.V2K14GroupEvidence0658
public import DistinctCycleLengths.V2K14GroupEvidence0659
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0660
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence0661
public import DistinctCycleLengths.V2K14GroupEvidence0662
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0663

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row656 : RowHistogram (V2K14MovingAffine05.part2[0]) := by
  let r := V2K14MovingAffine05.part2[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R656.groups R656.strict
  · rw [show r.sourceIndex = 687 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R656.tape R656.word (explicit_masks _) R656.groups
      R656.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R656.weights by decide +kernel]
        exact R656.endpoints_ok) (sorted_of_strict _ R656.strict)

theorem row657 : RowHistogram (V2K14MovingAffine05.part2[1]) := by
  let r := V2K14MovingAffine05.part2[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R657.groups R657.strict
  · rw [show r.sourceIndex = 688 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R657.tape R657.word (explicit_masks _) R657.groups
      R657.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R657.weights by decide +kernel]
        exact R657.endpoints_ok) (sorted_of_strict _ R657.strict)

theorem row658 : RowHistogram (V2K14MovingAffine05.part2[2]) := by
  let r := V2K14MovingAffine05.part2[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R658.groups R658.strict
  · rw [show r.sourceIndex = 689 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R658.tape R658.word (explicit_masks _) R658.groups
      R658.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R658.weights by decide +kernel]
        exact R658.endpoints_ok) (sorted_of_strict _ R658.strict)

theorem row659 : RowHistogram (V2K14MovingAffine05.part2[3]) := by
  let r := V2K14MovingAffine05.part2[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R659.groups R659.strict
  · rw [show r.sourceIndex = 690 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R659.tape R659.word (explicit_masks _) R659.groups
      R659.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R659.weights by decide +kernel]
        exact R659.endpoints_ok) (sorted_of_strict _ R659.strict)

theorem row660 : RowHistogram (V2K14MovingAffine05.part2[4]) := by
  let r := V2K14MovingAffine05.part2[4]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R660.groups R660.strict
  · rw [show r.sourceIndex = 691 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R660.tape R660.word (explicit_masks _) R660.groups
      R660.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R660.weights by decide +kernel]
        exact R660.endpoints_ok) (sorted_of_strict _ R660.strict)

theorem row661 : RowHistogram (V2K14MovingAffine05.part2[5]) := by
  let r := V2K14MovingAffine05.part2[5]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R661.groups R661.strict
  · rw [show r.sourceIndex = 692 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R661.tape R661.word (explicit_masks _) R661.groups
      R661.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R661.weights by decide +kernel]
        exact R661.endpoints_ok) (sorted_of_strict _ R661.strict)

theorem row662 : RowHistogram (V2K14MovingAffine05.part2[6]) := by
  let r := V2K14MovingAffine05.part2[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R662.groups R662.strict
  · rw [show r.sourceIndex = 693 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R662.tape R662.word (explicit_masks _) R662.groups
      R662.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R662.weights by decide +kernel]
        exact R662.endpoints_ok) (sorted_of_strict _ R662.strict)

theorem row663 : RowHistogram (V2K14MovingAffine05.part2[7]) := by
  let r := V2K14MovingAffine05.part2[7]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R663.groups R663.strict
  · rw [show r.sourceIndex = 694 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R663.tape R663.word (explicit_masks _) R663.groups
      R663.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R663.weights by decide +kernel]
        exact R663.endpoints_ok) (sorted_of_strict _ R663.strict)

theorem V2K14GroupRows082_covered : ∀ r ∈ V2K14MovingAffine05.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row656
  · exact row657
  · exact row658
  · exact row659
  · exact row660
  · exact row661
  · exact row662
  · exact row663

end DistinctCycleLengths.V2K14Moving.GroupChecks
