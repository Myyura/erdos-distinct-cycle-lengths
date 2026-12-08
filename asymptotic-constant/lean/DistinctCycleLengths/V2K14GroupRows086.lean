module
public import DistinctCycleLengths.V2K14MovingAffine05
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0688
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0689
public import DistinctCycleLengths.V2K14GroupEvidence0690
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0691
public import DistinctCycleLengths.V2K14GroupEvidence0692
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0693
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0694
public import DistinctCycleLengths.V2K14GroupEvidence0695

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row688 : RowHistogram (V2K14MovingAffine05.part6[0]) := by
  let r := V2K14MovingAffine05.part6[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R688.groups R688.strict
  · rw [show r.sourceIndex = 719 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R688.tape R688.word (explicit_masks _) R688.groups
      R688.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R688.weights by decide +kernel]
        exact R688.endpoints_ok) (sorted_of_strict _ R688.strict)

theorem row689 : RowHistogram (V2K14MovingAffine05.part6[1]) := by
  let r := V2K14MovingAffine05.part6[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R689.groups R689.strict
  · rw [show r.sourceIndex = 720 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R689.tape R689.word (explicit_masks _) R689.groups
      R689.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R689.weights by decide +kernel]
        exact R689.endpoints_ok) (sorted_of_strict _ R689.strict)

theorem row690 : RowHistogram (V2K14MovingAffine05.part6[2]) := by
  let r := V2K14MovingAffine05.part6[2]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R690.groups R690.strict
  · rw [show r.sourceIndex = 721 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R690.tape R690.word (explicit_masks _) R690.groups
      R690.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R690.weights by decide +kernel]
        exact R690.endpoints_ok) (sorted_of_strict _ R690.strict)

theorem row691 : RowHistogram (V2K14MovingAffine05.part6[3]) := by
  let r := V2K14MovingAffine05.part6[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R691.groups R691.strict
  · rw [show r.sourceIndex = 722 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R691.tape R691.word (explicit_masks _) R691.groups
      R691.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R691.weights by decide +kernel]
        exact R691.endpoints_ok) (sorted_of_strict _ R691.strict)

theorem row692 : RowHistogram (V2K14MovingAffine05.part6[4]) := by
  let r := V2K14MovingAffine05.part6[4]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R692.groups R692.strict
  · rw [show r.sourceIndex = 723 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R692.tape R692.word (explicit_masks _) R692.groups
      R692.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R692.weights by decide +kernel]
        exact R692.endpoints_ok) (sorted_of_strict _ R692.strict)

theorem row693 : RowHistogram (V2K14MovingAffine05.part6[5]) := by
  let r := V2K14MovingAffine05.part6[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R693.groups R693.strict
  · rw [show r.sourceIndex = 724 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R693.tape R693.word (explicit_masks _) R693.groups
      R693.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R693.weights by decide +kernel]
        exact R693.endpoints_ok) (sorted_of_strict _ R693.strict)

theorem row694 : RowHistogram (V2K14MovingAffine05.part6[6]) := by
  let r := V2K14MovingAffine05.part6[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R694.groups R694.strict
  · rw [show r.sourceIndex = 725 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R694.tape R694.word (explicit_masks _) R694.groups
      R694.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R694.weights by decide +kernel]
        exact R694.endpoints_ok) (sorted_of_strict _ R694.strict)

theorem row695 : RowHistogram (V2K14MovingAffine05.part6[7]) := by
  let r := V2K14MovingAffine05.part6[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R695.groups R695.strict
  · rw [show r.sourceIndex = 726 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R695.tape R695.word (explicit_masks _) R695.groups
      R695.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R695.weights by decide +kernel]
        exact R695.endpoints_ok) (sorted_of_strict _ R695.strict)

theorem V2K14GroupRows086_covered : ∀ r ∈ V2K14MovingAffine05.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row688
  · exact row689
  · exact row690
  · exact row691
  · exact row692
  · exact row693
  · exact row694
  · exact row695

end DistinctCycleLengths.V2K14Moving.GroupChecks
