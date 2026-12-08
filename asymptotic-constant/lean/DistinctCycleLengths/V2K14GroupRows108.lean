module
public import DistinctCycleLengths.V2K14MovingAffine06
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0864
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0865
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0866
public import DistinctCycleLengths.V2K14Shape10
public import DistinctCycleLengths.V2K14GroupEvidence0867
public import DistinctCycleLengths.V2K14GroupEvidence0868
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0869
public import DistinctCycleLengths.V2K14GroupEvidence0870
public import DistinctCycleLengths.V2K14GroupEvidence0871
public import DistinctCycleLengths.V2K14Shape31

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row864 : RowHistogram (V2K14MovingAffine06.part12[0]) := by
  let r := V2K14MovingAffine06.part12[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R864.groups R864.strict
  · rw [show r.sourceIndex = 895 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R864.tape R864.word (explicit_masks _) R864.groups
      R864.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R864.weights by decide +kernel]
        exact R864.endpoints_ok) (sorted_of_strict _ R864.strict)

theorem row865 : RowHistogram (V2K14MovingAffine06.part12[1]) := by
  let r := V2K14MovingAffine06.part12[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R865.groups R865.strict
  · rw [show r.sourceIndex = 896 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R865.tape R865.word (explicit_masks _) R865.groups
      R865.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R865.weights by decide +kernel]
        exact R865.endpoints_ok) (sorted_of_strict _ R865.strict)

theorem row866 : RowHistogram (V2K14MovingAffine06.part12[2]) := by
  let r := V2K14MovingAffine06.part12[2]
  let s := Spectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R866.groups R866.strict
  · rw [show r.sourceIndex = 897 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R866.tape R866.word (explicit_masks _) R866.groups
      R866.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R866.weights by decide +kernel]
        exact R866.endpoints_ok) (sorted_of_strict _ R866.strict)

theorem row867 : RowHistogram (V2K14MovingAffine06.part12[3]) := by
  let r := V2K14MovingAffine06.part12[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R867.groups R867.strict
  · rw [show r.sourceIndex = 898 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R867.tape R867.word (explicit_masks _) R867.groups
      R867.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R867.weights by decide +kernel]
        exact R867.endpoints_ok) (sorted_of_strict _ R867.strict)

theorem row868 : RowHistogram (V2K14MovingAffine06.part12[4]) := by
  let r := V2K14MovingAffine06.part12[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R868.groups R868.strict
  · rw [show r.sourceIndex = 899 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R868.tape R868.word (explicit_masks _) R868.groups
      R868.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R868.weights by decide +kernel]
        exact R868.endpoints_ok) (sorted_of_strict _ R868.strict)

theorem row869 : RowHistogram (V2K14MovingAffine06.part12[5]) := by
  let r := V2K14MovingAffine06.part12[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R869.groups R869.strict
  · rw [show r.sourceIndex = 900 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R869.tape R869.word (explicit_masks _) R869.groups
      R869.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R869.weights by decide +kernel]
        exact R869.endpoints_ok) (sorted_of_strict _ R869.strict)

theorem row870 : RowHistogram (V2K14MovingAffine06.part12[6]) := by
  let r := V2K14MovingAffine06.part12[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R870.groups R870.strict
  · rw [show r.sourceIndex = 901 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R870.tape R870.word (explicit_masks _) R870.groups
      R870.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R870.weights by decide +kernel]
        exact R870.endpoints_ok) (sorted_of_strict _ R870.strict)

theorem row871 : RowHistogram (V2K14MovingAffine06.part12[7]) := by
  let r := V2K14MovingAffine06.part12[7]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R871.groups R871.strict
  · rw [show r.sourceIndex = 902 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R871.tape R871.word (explicit_masks _) R871.groups
      R871.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R871.weights by decide +kernel]
        exact R871.endpoints_ok) (sorted_of_strict _ R871.strict)

theorem V2K14GroupRows108_covered : ∀ r ∈ V2K14MovingAffine06.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row864
  · exact row865
  · exact row866
  · exact row867
  · exact row868
  · exact row869
  · exact row870
  · exact row871

end DistinctCycleLengths.V2K14Moving.GroupChecks
