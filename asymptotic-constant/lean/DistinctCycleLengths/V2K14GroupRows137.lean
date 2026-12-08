module
public import DistinctCycleLengths.V2K14MovingAffine08
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1096
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1097
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1098
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1099
public import DistinctCycleLengths.V2K14GroupEvidence1100
public import DistinctCycleLengths.V2K14GroupEvidence1101
public import DistinctCycleLengths.V2K14GroupEvidence1102
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1103

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1096 : RowHistogram (V2K14MovingAffine08.part9[0]) := by
  let r := V2K14MovingAffine08.part9[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1096.groups R1096.strict
  · rw [show r.sourceIndex = 1127 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1096.tape R1096.word (explicit_masks _) R1096.groups
      R1096.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1096.weights by decide +kernel]
        exact R1096.endpoints_ok) (sorted_of_strict _ R1096.strict)

theorem row1097 : RowHistogram (V2K14MovingAffine08.part9[1]) := by
  let r := V2K14MovingAffine08.part9[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1097.groups R1097.strict
  · rw [show r.sourceIndex = 1128 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1097.tape R1097.word (explicit_masks _) R1097.groups
      R1097.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1097.weights by decide +kernel]
        exact R1097.endpoints_ok) (sorted_of_strict _ R1097.strict)

theorem row1098 : RowHistogram (V2K14MovingAffine08.part9[2]) := by
  let r := V2K14MovingAffine08.part9[2]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1098.groups R1098.strict
  · rw [show r.sourceIndex = 1129 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1098.tape R1098.word (explicit_masks _) R1098.groups
      R1098.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1098.weights by decide +kernel]
        exact R1098.endpoints_ok) (sorted_of_strict _ R1098.strict)

theorem row1099 : RowHistogram (V2K14MovingAffine08.part9[3]) := by
  let r := V2K14MovingAffine08.part9[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1099.groups R1099.strict
  · rw [show r.sourceIndex = 1130 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1099.tape R1099.word (explicit_masks _) R1099.groups
      R1099.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1099.weights by decide +kernel]
        exact R1099.endpoints_ok) (sorted_of_strict _ R1099.strict)

theorem row1100 : RowHistogram (V2K14MovingAffine08.part9[4]) := by
  let r := V2K14MovingAffine08.part9[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1100.groups R1100.strict
  · rw [show r.sourceIndex = 1131 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1100.tape R1100.word (explicit_masks _) R1100.groups
      R1100.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1100.weights by decide +kernel]
        exact R1100.endpoints_ok) (sorted_of_strict _ R1100.strict)

theorem row1101 : RowHistogram (V2K14MovingAffine08.part9[5]) := by
  let r := V2K14MovingAffine08.part9[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1101.groups R1101.strict
  · rw [show r.sourceIndex = 1132 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1101.tape R1101.word (explicit_masks _) R1101.groups
      R1101.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1101.weights by decide +kernel]
        exact R1101.endpoints_ok) (sorted_of_strict _ R1101.strict)

theorem row1102 : RowHistogram (V2K14MovingAffine08.part9[6]) := by
  let r := V2K14MovingAffine08.part9[6]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1102.groups R1102.strict
  · rw [show r.sourceIndex = 1133 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1102.tape R1102.word (explicit_masks _) R1102.groups
      R1102.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1102.weights by decide +kernel]
        exact R1102.endpoints_ok) (sorted_of_strict _ R1102.strict)

theorem row1103 : RowHistogram (V2K14MovingAffine08.part9[7]) := by
  let r := V2K14MovingAffine08.part9[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1103.groups R1103.strict
  · rw [show r.sourceIndex = 1134 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1103.tape R1103.word (explicit_masks _) R1103.groups
      R1103.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1103.weights by decide +kernel]
        exact R1103.endpoints_ok) (sorted_of_strict _ R1103.strict)

theorem V2K14GroupRows137_covered : ∀ r ∈ V2K14MovingAffine08.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1096
  · exact row1097
  · exact row1098
  · exact row1099
  · exact row1100
  · exact row1101
  · exact row1102
  · exact row1103

end DistinctCycleLengths.V2K14Moving.GroupChecks
