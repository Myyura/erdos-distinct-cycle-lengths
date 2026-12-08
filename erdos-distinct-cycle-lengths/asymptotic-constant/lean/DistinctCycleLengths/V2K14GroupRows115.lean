module
public import DistinctCycleLengths.V2K14MovingAffine07
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0920
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0921
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0922
public import DistinctCycleLengths.V2K14GroupEvidence0923
public import DistinctCycleLengths.V2K14GroupEvidence0924
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence0925
public import DistinctCycleLengths.V2K14GroupEvidence0926
public import DistinctCycleLengths.V2K14GroupEvidence0927
public import DistinctCycleLengths.V2K14Shape17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row920 : RowHistogram (V2K14MovingAffine07.part3[0]) := by
  let r := V2K14MovingAffine07.part3[0]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R920.groups R920.strict
  · rw [show r.sourceIndex = 951 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R920.tape R920.word (explicit_masks _) R920.groups
      R920.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R920.weights by decide +kernel]
        exact R920.endpoints_ok) (sorted_of_strict _ R920.strict)

theorem row921 : RowHistogram (V2K14MovingAffine07.part3[1]) := by
  let r := V2K14MovingAffine07.part3[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R921.groups R921.strict
  · rw [show r.sourceIndex = 952 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R921.tape R921.word (explicit_masks _) R921.groups
      R921.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R921.weights by decide +kernel]
        exact R921.endpoints_ok) (sorted_of_strict _ R921.strict)

theorem row922 : RowHistogram (V2K14MovingAffine07.part3[2]) := by
  let r := V2K14MovingAffine07.part3[2]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R922.groups R922.strict
  · rw [show r.sourceIndex = 953 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R922.tape R922.word (explicit_masks _) R922.groups
      R922.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R922.weights by decide +kernel]
        exact R922.endpoints_ok) (sorted_of_strict _ R922.strict)

theorem row923 : RowHistogram (V2K14MovingAffine07.part3[3]) := by
  let r := V2K14MovingAffine07.part3[3]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R923.groups R923.strict
  · rw [show r.sourceIndex = 954 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R923.tape R923.word (explicit_masks _) R923.groups
      R923.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R923.weights by decide +kernel]
        exact R923.endpoints_ok) (sorted_of_strict _ R923.strict)

theorem row924 : RowHistogram (V2K14MovingAffine07.part3[4]) := by
  let r := V2K14MovingAffine07.part3[4]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R924.groups R924.strict
  · rw [show r.sourceIndex = 955 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R924.tape R924.word (explicit_masks _) R924.groups
      R924.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R924.weights by decide +kernel]
        exact R924.endpoints_ok) (sorted_of_strict _ R924.strict)

theorem row925 : RowHistogram (V2K14MovingAffine07.part3[5]) := by
  let r := V2K14MovingAffine07.part3[5]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R925.groups R925.strict
  · rw [show r.sourceIndex = 956 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R925.tape R925.word (explicit_masks _) R925.groups
      R925.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R925.weights by decide +kernel]
        exact R925.endpoints_ok) (sorted_of_strict _ R925.strict)

theorem row926 : RowHistogram (V2K14MovingAffine07.part3[6]) := by
  let r := V2K14MovingAffine07.part3[6]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R926.groups R926.strict
  · rw [show r.sourceIndex = 957 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R926.tape R926.word (explicit_masks _) R926.groups
      R926.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R926.weights by decide +kernel]
        exact R926.endpoints_ok) (sorted_of_strict _ R926.strict)

theorem row927 : RowHistogram (V2K14MovingAffine07.part3[7]) := by
  let r := V2K14MovingAffine07.part3[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R927.groups R927.strict
  · rw [show r.sourceIndex = 958 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R927.tape R927.word (explicit_masks _) R927.groups
      R927.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R927.weights by decide +kernel]
        exact R927.endpoints_ok) (sorted_of_strict _ R927.strict)

theorem V2K14GroupRows115_covered : ∀ r ∈ V2K14MovingAffine07.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row920
  · exact row921
  · exact row922
  · exact row923
  · exact row924
  · exact row925
  · exact row926
  · exact row927

end DistinctCycleLengths.V2K14Moving.GroupChecks
