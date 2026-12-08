module
public import DistinctCycleLengths.V2K14MovingAffine05
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0672
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0673
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0674
public import DistinctCycleLengths.V2K14GroupEvidence0675
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0676
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0677
public import DistinctCycleLengths.V2K14GroupEvidence0678
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence0679

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row672 : RowHistogram (V2K14MovingAffine05.part4[0]) := by
  let r := V2K14MovingAffine05.part4[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R672.groups R672.strict
  · rw [show r.sourceIndex = 703 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R672.tape R672.word (explicit_masks _) R672.groups
      R672.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R672.weights by decide +kernel]
        exact R672.endpoints_ok) (sorted_of_strict _ R672.strict)

theorem row673 : RowHistogram (V2K14MovingAffine05.part4[1]) := by
  let r := V2K14MovingAffine05.part4[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R673.groups R673.strict
  · rw [show r.sourceIndex = 704 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R673.tape R673.word (explicit_masks _) R673.groups
      R673.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R673.weights by decide +kernel]
        exact R673.endpoints_ok) (sorted_of_strict _ R673.strict)

theorem row674 : RowHistogram (V2K14MovingAffine05.part4[2]) := by
  let r := V2K14MovingAffine05.part4[2]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R674.groups R674.strict
  · rw [show r.sourceIndex = 705 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R674.tape R674.word (explicit_masks _) R674.groups
      R674.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R674.weights by decide +kernel]
        exact R674.endpoints_ok) (sorted_of_strict _ R674.strict)

theorem row675 : RowHistogram (V2K14MovingAffine05.part4[3]) := by
  let r := V2K14MovingAffine05.part4[3]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R675.groups R675.strict
  · rw [show r.sourceIndex = 706 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R675.tape R675.word (explicit_masks _) R675.groups
      R675.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R675.weights by decide +kernel]
        exact R675.endpoints_ok) (sorted_of_strict _ R675.strict)

theorem row676 : RowHistogram (V2K14MovingAffine05.part4[4]) := by
  let r := V2K14MovingAffine05.part4[4]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R676.groups R676.strict
  · rw [show r.sourceIndex = 707 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R676.tape R676.word (explicit_masks _) R676.groups
      R676.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R676.weights by decide +kernel]
        exact R676.endpoints_ok) (sorted_of_strict _ R676.strict)

theorem row677 : RowHistogram (V2K14MovingAffine05.part4[5]) := by
  let r := V2K14MovingAffine05.part4[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R677.groups R677.strict
  · rw [show r.sourceIndex = 708 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R677.tape R677.word (explicit_masks _) R677.groups
      R677.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R677.weights by decide +kernel]
        exact R677.endpoints_ok) (sorted_of_strict _ R677.strict)

theorem row678 : RowHistogram (V2K14MovingAffine05.part4[6]) := by
  let r := V2K14MovingAffine05.part4[6]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R678.groups R678.strict
  · rw [show r.sourceIndex = 709 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R678.tape R678.word (explicit_masks _) R678.groups
      R678.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R678.weights by decide +kernel]
        exact R678.endpoints_ok) (sorted_of_strict _ R678.strict)

theorem row679 : RowHistogram (V2K14MovingAffine05.part4[7]) := by
  let r := V2K14MovingAffine05.part4[7]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R679.groups R679.strict
  · rw [show r.sourceIndex = 710 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R679.tape R679.word (explicit_masks _) R679.groups
      R679.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R679.weights by decide +kernel]
        exact R679.endpoints_ok) (sorted_of_strict _ R679.strict)

theorem V2K14GroupRows084_covered : ∀ r ∈ V2K14MovingAffine05.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row672
  · exact row673
  · exact row674
  · exact row675
  · exact row676
  · exact row677
  · exact row678
  · exact row679

end DistinctCycleLengths.V2K14Moving.GroupChecks
