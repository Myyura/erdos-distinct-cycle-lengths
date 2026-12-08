module
public import DistinctCycleLengths.V2K14MovingAffine06
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0872
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0873
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0874
public import DistinctCycleLengths.V2K14GroupEvidence0875
public import DistinctCycleLengths.V2K14GroupEvidence0876
public import DistinctCycleLengths.V2K14GroupEvidence0877
public import DistinctCycleLengths.V2K14GroupEvidence0878
public import DistinctCycleLengths.V2K14GroupEvidence0879
public import DistinctCycleLengths.V2K14Shape21

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row872 : RowHistogram (V2K14MovingAffine06.part13[0]) := by
  let r := V2K14MovingAffine06.part13[0]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R872.groups R872.strict
  · rw [show r.sourceIndex = 903 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R872.tape R872.word (explicit_masks _) R872.groups
      R872.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R872.weights by decide +kernel]
        exact R872.endpoints_ok) (sorted_of_strict _ R872.strict)

theorem row873 : RowHistogram (V2K14MovingAffine06.part13[1]) := by
  let r := V2K14MovingAffine06.part13[1]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R873.groups R873.strict
  · rw [show r.sourceIndex = 904 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R873.tape R873.word (explicit_masks _) R873.groups
      R873.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R873.weights by decide +kernel]
        exact R873.endpoints_ok) (sorted_of_strict _ R873.strict)

theorem row874 : RowHistogram (V2K14MovingAffine06.part13[2]) := by
  let r := V2K14MovingAffine06.part13[2]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R874.groups R874.strict
  · rw [show r.sourceIndex = 905 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R874.tape R874.word (explicit_masks _) R874.groups
      R874.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R874.weights by decide +kernel]
        exact R874.endpoints_ok) (sorted_of_strict _ R874.strict)

theorem row875 : RowHistogram (V2K14MovingAffine06.part13[3]) := by
  let r := V2K14MovingAffine06.part13[3]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R875.groups R875.strict
  · rw [show r.sourceIndex = 906 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R875.tape R875.word (explicit_masks _) R875.groups
      R875.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R875.weights by decide +kernel]
        exact R875.endpoints_ok) (sorted_of_strict _ R875.strict)

theorem row876 : RowHistogram (V2K14MovingAffine06.part13[4]) := by
  let r := V2K14MovingAffine06.part13[4]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R876.groups R876.strict
  · rw [show r.sourceIndex = 907 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R876.tape R876.word (explicit_masks _) R876.groups
      R876.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R876.weights by decide +kernel]
        exact R876.endpoints_ok) (sorted_of_strict _ R876.strict)

theorem row877 : RowHistogram (V2K14MovingAffine06.part13[5]) := by
  let r := V2K14MovingAffine06.part13[5]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R877.groups R877.strict
  · rw [show r.sourceIndex = 908 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R877.tape R877.word (explicit_masks _) R877.groups
      R877.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R877.weights by decide +kernel]
        exact R877.endpoints_ok) (sorted_of_strict _ R877.strict)

theorem row878 : RowHistogram (V2K14MovingAffine06.part13[6]) := by
  let r := V2K14MovingAffine06.part13[6]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R878.groups R878.strict
  · rw [show r.sourceIndex = 909 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R878.tape R878.word (explicit_masks _) R878.groups
      R878.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R878.weights by decide +kernel]
        exact R878.endpoints_ok) (sorted_of_strict _ R878.strict)

theorem row879 : RowHistogram (V2K14MovingAffine06.part13[7]) := by
  let r := V2K14MovingAffine06.part13[7]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R879.groups R879.strict
  · rw [show r.sourceIndex = 910 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R879.tape R879.word (explicit_masks _) R879.groups
      R879.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R879.weights by decide +kernel]
        exact R879.endpoints_ok) (sorted_of_strict _ R879.strict)

theorem V2K14GroupRows109_covered : ∀ r ∈ V2K14MovingAffine06.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row872
  · exact row873
  · exact row874
  · exact row875
  · exact row876
  · exact row877
  · exact row878
  · exact row879

end DistinctCycleLengths.V2K14Moving.GroupChecks
