module
public import DistinctCycleLengths.V2K14MovingAffine08
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1064
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1065
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1066
public import DistinctCycleLengths.V2K14Shape18
public import DistinctCycleLengths.V2K14GroupEvidence1067
public import DistinctCycleLengths.V2K14GroupEvidence1068
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1069
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence1070
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1071

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1064 : RowHistogram (V2K14MovingAffine08.part5[0]) := by
  let r := V2K14MovingAffine08.part5[0]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1064.groups R1064.strict
  · rw [show r.sourceIndex = 1095 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1064.tape R1064.word (explicit_masks _) R1064.groups
      R1064.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1064.weights by decide +kernel]
        exact R1064.endpoints_ok) (sorted_of_strict _ R1064.strict)

theorem row1065 : RowHistogram (V2K14MovingAffine08.part5[1]) := by
  let r := V2K14MovingAffine08.part5[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1065.groups R1065.strict
  · rw [show r.sourceIndex = 1096 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1065.tape R1065.word (explicit_masks _) R1065.groups
      R1065.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1065.weights by decide +kernel]
        exact R1065.endpoints_ok) (sorted_of_strict _ R1065.strict)

theorem row1066 : RowHistogram (V2K14MovingAffine08.part5[2]) := by
  let r := V2K14MovingAffine08.part5[2]
  let s := Spectra.shape72
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1066.groups R1066.strict
  · rw [show r.sourceIndex = 1097 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1066.tape R1066.word (explicit_masks _) R1066.groups
      R1066.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1066.weights by decide +kernel]
        exact R1066.endpoints_ok) (sorted_of_strict _ R1066.strict)

theorem row1067 : RowHistogram (V2K14MovingAffine08.part5[3]) := by
  let r := V2K14MovingAffine08.part5[3]
  let s := Spectra.shape72
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1067.groups R1067.strict
  · rw [show r.sourceIndex = 1098 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1067.tape R1067.word (explicit_masks _) R1067.groups
      R1067.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1067.weights by decide +kernel]
        exact R1067.endpoints_ok) (sorted_of_strict _ R1067.strict)

theorem row1068 : RowHistogram (V2K14MovingAffine08.part5[4]) := by
  let r := V2K14MovingAffine08.part5[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1068.groups R1068.strict
  · rw [show r.sourceIndex = 1099 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1068.tape R1068.word (explicit_masks _) R1068.groups
      R1068.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1068.weights by decide +kernel]
        exact R1068.endpoints_ok) (sorted_of_strict _ R1068.strict)

theorem row1069 : RowHistogram (V2K14MovingAffine08.part5[5]) := by
  let r := V2K14MovingAffine08.part5[5]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1069.groups R1069.strict
  · rw [show r.sourceIndex = 1100 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1069.tape R1069.word (explicit_masks _) R1069.groups
      R1069.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1069.weights by decide +kernel]
        exact R1069.endpoints_ok) (sorted_of_strict _ R1069.strict)

theorem row1070 : RowHistogram (V2K14MovingAffine08.part5[6]) := by
  let r := V2K14MovingAffine08.part5[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1070.groups R1070.strict
  · rw [show r.sourceIndex = 1101 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1070.tape R1070.word (explicit_masks _) R1070.groups
      R1070.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1070.weights by decide +kernel]
        exact R1070.endpoints_ok) (sorted_of_strict _ R1070.strict)

theorem row1071 : RowHistogram (V2K14MovingAffine08.part5[7]) := by
  let r := V2K14MovingAffine08.part5[7]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1071.groups R1071.strict
  · rw [show r.sourceIndex = 1102 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1071.tape R1071.word (explicit_masks _) R1071.groups
      R1071.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1071.weights by decide +kernel]
        exact R1071.endpoints_ok) (sorted_of_strict _ R1071.strict)

theorem V2K14GroupRows133_covered : ∀ r ∈ V2K14MovingAffine08.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1064
  · exact row1065
  · exact row1066
  · exact row1067
  · exact row1068
  · exact row1069
  · exact row1070
  · exact row1071

end DistinctCycleLengths.V2K14Moving.GroupChecks
