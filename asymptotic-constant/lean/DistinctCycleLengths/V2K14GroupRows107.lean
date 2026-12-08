module
public import DistinctCycleLengths.V2K14MovingAffine06
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0856
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0857
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0858
public import DistinctCycleLengths.V2K14GroupEvidence0859
public import DistinctCycleLengths.V2K14Shape14
public import DistinctCycleLengths.V2K14GroupEvidence0860
public import DistinctCycleLengths.V2K14GroupEvidence0861
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0862
public import DistinctCycleLengths.V2K14GroupEvidence0863
public import DistinctCycleLengths.V2K14Shape00

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row856 : RowHistogram (V2K14MovingAffine06.part11[0]) := by
  let r := V2K14MovingAffine06.part11[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R856.groups R856.strict
  · rw [show r.sourceIndex = 887 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R856.tape R856.word (explicit_masks _) R856.groups
      R856.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R856.weights by decide +kernel]
        exact R856.endpoints_ok) (sorted_of_strict _ R856.strict)

theorem row857 : RowHistogram (V2K14MovingAffine06.part11[1]) := by
  let r := V2K14MovingAffine06.part11[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R857.groups R857.strict
  · rw [show r.sourceIndex = 888 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R857.tape R857.word (explicit_masks _) R857.groups
      R857.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R857.weights by decide +kernel]
        exact R857.endpoints_ok) (sorted_of_strict _ R857.strict)

theorem row858 : RowHistogram (V2K14MovingAffine06.part11[2]) := by
  let r := V2K14MovingAffine06.part11[2]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R858.groups R858.strict
  · rw [show r.sourceIndex = 889 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R858.tape R858.word (explicit_masks _) R858.groups
      R858.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R858.weights by decide +kernel]
        exact R858.endpoints_ok) (sorted_of_strict _ R858.strict)

theorem row859 : RowHistogram (V2K14MovingAffine06.part11[3]) := by
  let r := V2K14MovingAffine06.part11[3]
  let s := Spectra.shape58
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R859.groups R859.strict
  · rw [show r.sourceIndex = 890 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R859.tape R859.word (explicit_masks _) R859.groups
      R859.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R859.weights by decide +kernel]
        exact R859.endpoints_ok) (sorted_of_strict _ R859.strict)

theorem row860 : RowHistogram (V2K14MovingAffine06.part11[4]) := by
  let r := V2K14MovingAffine06.part11[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R860.groups R860.strict
  · rw [show r.sourceIndex = 891 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R860.tape R860.word (explicit_masks _) R860.groups
      R860.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R860.weights by decide +kernel]
        exact R860.endpoints_ok) (sorted_of_strict _ R860.strict)

theorem row861 : RowHistogram (V2K14MovingAffine06.part11[5]) := by
  let r := V2K14MovingAffine06.part11[5]
  let s := Spectra.shape18
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R861.groups R861.strict
  · rw [show r.sourceIndex = 892 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R861.tape R861.word (explicit_masks _) R861.groups
      R861.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R861.weights by decide +kernel]
        exact R861.endpoints_ok) (sorted_of_strict _ R861.strict)

theorem row862 : RowHistogram (V2K14MovingAffine06.part11[6]) := by
  let r := V2K14MovingAffine06.part11[6]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R862.groups R862.strict
  · rw [show r.sourceIndex = 893 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R862.tape R862.word (explicit_masks _) R862.groups
      R862.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R862.weights by decide +kernel]
        exact R862.endpoints_ok) (sorted_of_strict _ R862.strict)

theorem row863 : RowHistogram (V2K14MovingAffine06.part11[7]) := by
  let r := V2K14MovingAffine06.part11[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R863.groups R863.strict
  · rw [show r.sourceIndex = 894 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R863.tape R863.word (explicit_masks _) R863.groups
      R863.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R863.weights by decide +kernel]
        exact R863.endpoints_ok) (sorted_of_strict _ R863.strict)

theorem V2K14GroupRows107_covered : ∀ r ∈ V2K14MovingAffine06.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row856
  · exact row857
  · exact row858
  · exact row859
  · exact row860
  · exact row861
  · exact row862
  · exact row863

end DistinctCycleLengths.V2K14Moving.GroupChecks
