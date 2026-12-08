module
public import DistinctCycleLengths.V2K14MovingAffine06
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0808
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0809
public import DistinctCycleLengths.V2K14GroupEvidence0810
public import DistinctCycleLengths.V2K14GroupEvidence0811
public import DistinctCycleLengths.V2K14GroupEvidence0812
public import DistinctCycleLengths.V2K14GroupEvidence0813
public import DistinctCycleLengths.V2K14GroupEvidence0814
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence0815
public import DistinctCycleLengths.V2K14Shape00

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row808 : RowHistogram (V2K14MovingAffine06.part5[0]) := by
  let r := V2K14MovingAffine06.part5[0]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R808.groups R808.strict
  · rw [show r.sourceIndex = 839 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R808.tape R808.word (explicit_masks _) R808.groups
      R808.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R808.weights by decide +kernel]
        exact R808.endpoints_ok) (sorted_of_strict _ R808.strict)

theorem row809 : RowHistogram (V2K14MovingAffine06.part5[1]) := by
  let r := V2K14MovingAffine06.part5[1]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R809.groups R809.strict
  · rw [show r.sourceIndex = 840 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R809.tape R809.word (explicit_masks _) R809.groups
      R809.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R809.weights by decide +kernel]
        exact R809.endpoints_ok) (sorted_of_strict _ R809.strict)

theorem row810 : RowHistogram (V2K14MovingAffine06.part5[2]) := by
  let r := V2K14MovingAffine06.part5[2]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R810.groups R810.strict
  · rw [show r.sourceIndex = 841 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R810.tape R810.word (explicit_masks _) R810.groups
      R810.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R810.weights by decide +kernel]
        exact R810.endpoints_ok) (sorted_of_strict _ R810.strict)

theorem row811 : RowHistogram (V2K14MovingAffine06.part5[3]) := by
  let r := V2K14MovingAffine06.part5[3]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R811.groups R811.strict
  · rw [show r.sourceIndex = 842 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R811.tape R811.word (explicit_masks _) R811.groups
      R811.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R811.weights by decide +kernel]
        exact R811.endpoints_ok) (sorted_of_strict _ R811.strict)

theorem row812 : RowHistogram (V2K14MovingAffine06.part5[4]) := by
  let r := V2K14MovingAffine06.part5[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R812.groups R812.strict
  · rw [show r.sourceIndex = 843 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R812.tape R812.word (explicit_masks _) R812.groups
      R812.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R812.weights by decide +kernel]
        exact R812.endpoints_ok) (sorted_of_strict _ R812.strict)

theorem row813 : RowHistogram (V2K14MovingAffine06.part5[5]) := by
  let r := V2K14MovingAffine06.part5[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R813.groups R813.strict
  · rw [show r.sourceIndex = 844 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R813.tape R813.word (explicit_masks _) R813.groups
      R813.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R813.weights by decide +kernel]
        exact R813.endpoints_ok) (sorted_of_strict _ R813.strict)

theorem row814 : RowHistogram (V2K14MovingAffine06.part5[6]) := by
  let r := V2K14MovingAffine06.part5[6]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R814.groups R814.strict
  · rw [show r.sourceIndex = 845 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R814.tape R814.word (explicit_masks _) R814.groups
      R814.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R814.weights by decide +kernel]
        exact R814.endpoints_ok) (sorted_of_strict _ R814.strict)

theorem row815 : RowHistogram (V2K14MovingAffine06.part5[7]) := by
  let r := V2K14MovingAffine06.part5[7]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R815.groups R815.strict
  · rw [show r.sourceIndex = 846 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R815.tape R815.word (explicit_masks _) R815.groups
      R815.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R815.weights by decide +kernel]
        exact R815.endpoints_ok) (sorted_of_strict _ R815.strict)

theorem V2K14GroupRows101_covered : ∀ r ∈ V2K14MovingAffine06.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row808
  · exact row809
  · exact row810
  · exact row811
  · exact row812
  · exact row813
  · exact row814
  · exact row815

end DistinctCycleLengths.V2K14Moving.GroupChecks
