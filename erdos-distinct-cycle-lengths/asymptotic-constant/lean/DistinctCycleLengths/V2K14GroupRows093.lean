module
public import DistinctCycleLengths.V2K14MovingAffine05
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0744
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0745
public import DistinctCycleLengths.V2K14GroupEvidence0746
public import DistinctCycleLengths.V2K14GroupEvidence0747
public import DistinctCycleLengths.V2K14GroupEvidence0748
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0749
public import DistinctCycleLengths.V2K14GroupEvidence0750
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0751
public import DistinctCycleLengths.V2K14Shape22

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row744 : RowHistogram (V2K14MovingAffine05.part13[0]) := by
  let r := V2K14MovingAffine05.part13[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R744.groups R744.strict
  · rw [show r.sourceIndex = 775 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R744.tape R744.word (explicit_masks _) R744.groups
      R744.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R744.weights by decide +kernel]
        exact R744.endpoints_ok) (sorted_of_strict _ R744.strict)

theorem row745 : RowHistogram (V2K14MovingAffine05.part13[1]) := by
  let r := V2K14MovingAffine05.part13[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R745.groups R745.strict
  · rw [show r.sourceIndex = 776 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R745.tape R745.word (explicit_masks _) R745.groups
      R745.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R745.weights by decide +kernel]
        exact R745.endpoints_ok) (sorted_of_strict _ R745.strict)

theorem row746 : RowHistogram (V2K14MovingAffine05.part13[2]) := by
  let r := V2K14MovingAffine05.part13[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R746.groups R746.strict
  · rw [show r.sourceIndex = 777 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R746.tape R746.word (explicit_masks _) R746.groups
      R746.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R746.weights by decide +kernel]
        exact R746.endpoints_ok) (sorted_of_strict _ R746.strict)

theorem row747 : RowHistogram (V2K14MovingAffine05.part13[3]) := by
  let r := V2K14MovingAffine05.part13[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R747.groups R747.strict
  · rw [show r.sourceIndex = 778 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R747.tape R747.word (explicit_masks _) R747.groups
      R747.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R747.weights by decide +kernel]
        exact R747.endpoints_ok) (sorted_of_strict _ R747.strict)

theorem row748 : RowHistogram (V2K14MovingAffine05.part13[4]) := by
  let r := V2K14MovingAffine05.part13[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R748.groups R748.strict
  · rw [show r.sourceIndex = 779 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R748.tape R748.word (explicit_masks _) R748.groups
      R748.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R748.weights by decide +kernel]
        exact R748.endpoints_ok) (sorted_of_strict _ R748.strict)

theorem row749 : RowHistogram (V2K14MovingAffine05.part13[5]) := by
  let r := V2K14MovingAffine05.part13[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R749.groups R749.strict
  · rw [show r.sourceIndex = 780 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R749.tape R749.word (explicit_masks _) R749.groups
      R749.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R749.weights by decide +kernel]
        exact R749.endpoints_ok) (sorted_of_strict _ R749.strict)

theorem row750 : RowHistogram (V2K14MovingAffine05.part13[6]) := by
  let r := V2K14MovingAffine05.part13[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R750.groups R750.strict
  · rw [show r.sourceIndex = 781 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R750.tape R750.word (explicit_masks _) R750.groups
      R750.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R750.weights by decide +kernel]
        exact R750.endpoints_ok) (sorted_of_strict _ R750.strict)

theorem row751 : RowHistogram (V2K14MovingAffine05.part13[7]) := by
  let r := V2K14MovingAffine05.part13[7]
  let s := Spectra.shape90
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R751.groups R751.strict
  · rw [show r.sourceIndex = 782 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R751.tape R751.word (explicit_masks _) R751.groups
      R751.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R751.weights by decide +kernel]
        exact R751.endpoints_ok) (sorted_of_strict _ R751.strict)

theorem V2K14GroupRows093_covered : ∀ r ∈ V2K14MovingAffine05.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row744
  · exact row745
  · exact row746
  · exact row747
  · exact row748
  · exact row749
  · exact row750
  · exact row751

end DistinctCycleLengths.V2K14Moving.GroupChecks
