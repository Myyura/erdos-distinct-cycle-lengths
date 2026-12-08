module
public import DistinctCycleLengths.V2K14MovingAffine06
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0792
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence0793
public import DistinctCycleLengths.V2K14GroupEvidence0794
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0795
public import DistinctCycleLengths.V2K14GroupEvidence0796
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence0797
public import DistinctCycleLengths.V2K14GroupEvidence0798
public import DistinctCycleLengths.V2K14Shape22
public import DistinctCycleLengths.V2K14GroupEvidence0799
public import DistinctCycleLengths.V2K14Shape17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row792 : RowHistogram (V2K14MovingAffine06.part3[0]) := by
  let r := V2K14MovingAffine06.part3[0]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R792.groups R792.strict
  · rw [show r.sourceIndex = 823 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R792.tape R792.word (explicit_masks _) R792.groups
      R792.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R792.weights by decide +kernel]
        exact R792.endpoints_ok) (sorted_of_strict _ R792.strict)

theorem row793 : RowHistogram (V2K14MovingAffine06.part3[1]) := by
  let r := V2K14MovingAffine06.part3[1]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R793.groups R793.strict
  · rw [show r.sourceIndex = 824 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R793.tape R793.word (explicit_masks _) R793.groups
      R793.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R793.weights by decide +kernel]
        exact R793.endpoints_ok) (sorted_of_strict _ R793.strict)

theorem row794 : RowHistogram (V2K14MovingAffine06.part3[2]) := by
  let r := V2K14MovingAffine06.part3[2]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R794.groups R794.strict
  · rw [show r.sourceIndex = 825 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R794.tape R794.word (explicit_masks _) R794.groups
      R794.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R794.weights by decide +kernel]
        exact R794.endpoints_ok) (sorted_of_strict _ R794.strict)

theorem row795 : RowHistogram (V2K14MovingAffine06.part3[3]) := by
  let r := V2K14MovingAffine06.part3[3]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R795.groups R795.strict
  · rw [show r.sourceIndex = 826 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R795.tape R795.word (explicit_masks _) R795.groups
      R795.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R795.weights by decide +kernel]
        exact R795.endpoints_ok) (sorted_of_strict _ R795.strict)

theorem row796 : RowHistogram (V2K14MovingAffine06.part3[4]) := by
  let r := V2K14MovingAffine06.part3[4]
  let s := Spectra.shape101
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R796.groups R796.strict
  · rw [show r.sourceIndex = 827 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R796.tape R796.word (explicit_masks _) R796.groups
      R796.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R796.weights by decide +kernel]
        exact R796.endpoints_ok) (sorted_of_strict _ R796.strict)

theorem row797 : RowHistogram (V2K14MovingAffine06.part3[5]) := by
  let r := V2K14MovingAffine06.part3[5]
  let s := Spectra.shape101
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R797.groups R797.strict
  · rw [show r.sourceIndex = 828 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R797.tape R797.word (explicit_masks _) R797.groups
      R797.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R797.weights by decide +kernel]
        exact R797.endpoints_ok) (sorted_of_strict _ R797.strict)

theorem row798 : RowHistogram (V2K14MovingAffine06.part3[6]) := by
  let r := V2K14MovingAffine06.part3[6]
  let s := Spectra.shape91
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R798.groups R798.strict
  · rw [show r.sourceIndex = 829 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R798.tape R798.word (explicit_masks _) R798.groups
      R798.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R798.weights by decide +kernel]
        exact R798.endpoints_ok) (sorted_of_strict _ R798.strict)

theorem row799 : RowHistogram (V2K14MovingAffine06.part3[7]) := by
  let r := V2K14MovingAffine06.part3[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R799.groups R799.strict
  · rw [show r.sourceIndex = 830 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R799.tape R799.word (explicit_masks _) R799.groups
      R799.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R799.weights by decide +kernel]
        exact R799.endpoints_ok) (sorted_of_strict _ R799.strict)

theorem V2K14GroupRows099_covered : ∀ r ∈ V2K14MovingAffine06.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row792
  · exact row793
  · exact row794
  · exact row795
  · exact row796
  · exact row797
  · exact row798
  · exact row799

end DistinctCycleLengths.V2K14Moving.GroupChecks
