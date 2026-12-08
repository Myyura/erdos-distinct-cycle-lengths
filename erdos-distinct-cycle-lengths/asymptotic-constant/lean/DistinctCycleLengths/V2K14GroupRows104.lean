module
public import DistinctCycleLengths.V2K14MovingAffine06
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0832
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0833
public import DistinctCycleLengths.V2K14GroupEvidence0834
public import DistinctCycleLengths.V2K14GroupEvidence0835
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0836
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0837
public import DistinctCycleLengths.V2K14Shape21
public import DistinctCycleLengths.V2K14GroupEvidence0838
public import DistinctCycleLengths.V2K14GroupEvidence0839

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row832 : RowHistogram (V2K14MovingAffine06.part8[0]) := by
  let r := V2K14MovingAffine06.part8[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R832.groups R832.strict
  · rw [show r.sourceIndex = 863 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R832.tape R832.word (explicit_masks _) R832.groups
      R832.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R832.weights by decide +kernel]
        exact R832.endpoints_ok) (sorted_of_strict _ R832.strict)

theorem row833 : RowHistogram (V2K14MovingAffine06.part8[1]) := by
  let r := V2K14MovingAffine06.part8[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R833.groups R833.strict
  · rw [show r.sourceIndex = 864 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R833.tape R833.word (explicit_masks _) R833.groups
      R833.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R833.weights by decide +kernel]
        exact R833.endpoints_ok) (sorted_of_strict _ R833.strict)

theorem row834 : RowHistogram (V2K14MovingAffine06.part8[2]) := by
  let r := V2K14MovingAffine06.part8[2]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R834.groups R834.strict
  · rw [show r.sourceIndex = 865 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R834.tape R834.word (explicit_masks _) R834.groups
      R834.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R834.weights by decide +kernel]
        exact R834.endpoints_ok) (sorted_of_strict _ R834.strict)

theorem row835 : RowHistogram (V2K14MovingAffine06.part8[3]) := by
  let r := V2K14MovingAffine06.part8[3]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R835.groups R835.strict
  · rw [show r.sourceIndex = 866 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R835.tape R835.word (explicit_masks _) R835.groups
      R835.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R835.weights by decide +kernel]
        exact R835.endpoints_ok) (sorted_of_strict _ R835.strict)

theorem row836 : RowHistogram (V2K14MovingAffine06.part8[4]) := by
  let r := V2K14MovingAffine06.part8[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R836.groups R836.strict
  · rw [show r.sourceIndex = 867 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R836.tape R836.word (explicit_masks _) R836.groups
      R836.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R836.weights by decide +kernel]
        exact R836.endpoints_ok) (sorted_of_strict _ R836.strict)

theorem row837 : RowHistogram (V2K14MovingAffine06.part8[5]) := by
  let r := V2K14MovingAffine06.part8[5]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R837.groups R837.strict
  · rw [show r.sourceIndex = 868 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R837.tape R837.word (explicit_masks _) R837.groups
      R837.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R837.weights by decide +kernel]
        exact R837.endpoints_ok) (sorted_of_strict _ R837.strict)

theorem row838 : RowHistogram (V2K14MovingAffine06.part8[6]) := by
  let r := V2K14MovingAffine06.part8[6]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R838.groups R838.strict
  · rw [show r.sourceIndex = 869 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R838.tape R838.word (explicit_masks _) R838.groups
      R838.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R838.weights by decide +kernel]
        exact R838.endpoints_ok) (sorted_of_strict _ R838.strict)

theorem row839 : RowHistogram (V2K14MovingAffine06.part8[7]) := by
  let r := V2K14MovingAffine06.part8[7]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R839.groups R839.strict
  · rw [show r.sourceIndex = 870 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R839.tape R839.word (explicit_masks _) R839.groups
      R839.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R839.weights by decide +kernel]
        exact R839.endpoints_ok) (sorted_of_strict _ R839.strict)

theorem V2K14GroupRows104_covered : ∀ r ∈ V2K14MovingAffine06.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row832
  · exact row833
  · exact row834
  · exact row835
  · exact row836
  · exact row837
  · exact row838
  · exact row839

end DistinctCycleLengths.V2K14Moving.GroupChecks
