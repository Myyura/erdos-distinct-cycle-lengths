module
public import DistinctCycleLengths.V2K14MovingAffine08
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1072
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1073
public import DistinctCycleLengths.V2K14GroupEvidence1074
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1075
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1076
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1077
public import DistinctCycleLengths.V2K14GroupEvidence1078
public import DistinctCycleLengths.V2K14GroupEvidence1079

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1072 : RowHistogram (V2K14MovingAffine08.part6[0]) := by
  let r := V2K14MovingAffine08.part6[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1072.groups R1072.strict
  · rw [show r.sourceIndex = 1103 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1072.tape R1072.word (explicit_masks _) R1072.groups
      R1072.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1072.weights by decide +kernel]
        exact R1072.endpoints_ok) (sorted_of_strict _ R1072.strict)

theorem row1073 : RowHistogram (V2K14MovingAffine08.part6[1]) := by
  let r := V2K14MovingAffine08.part6[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1073.groups R1073.strict
  · rw [show r.sourceIndex = 1104 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1073.tape R1073.word (explicit_masks _) R1073.groups
      R1073.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1073.weights by decide +kernel]
        exact R1073.endpoints_ok) (sorted_of_strict _ R1073.strict)

theorem row1074 : RowHistogram (V2K14MovingAffine08.part6[2]) := by
  let r := V2K14MovingAffine08.part6[2]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1074.groups R1074.strict
  · rw [show r.sourceIndex = 1105 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1074.tape R1074.word (explicit_masks _) R1074.groups
      R1074.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1074.weights by decide +kernel]
        exact R1074.endpoints_ok) (sorted_of_strict _ R1074.strict)

theorem row1075 : RowHistogram (V2K14MovingAffine08.part6[3]) := by
  let r := V2K14MovingAffine08.part6[3]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1075.groups R1075.strict
  · rw [show r.sourceIndex = 1106 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1075.tape R1075.word (explicit_masks _) R1075.groups
      R1075.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1075.weights by decide +kernel]
        exact R1075.endpoints_ok) (sorted_of_strict _ R1075.strict)

theorem row1076 : RowHistogram (V2K14MovingAffine08.part6[4]) := by
  let r := V2K14MovingAffine08.part6[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1076.groups R1076.strict
  · rw [show r.sourceIndex = 1107 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1076.tape R1076.word (explicit_masks _) R1076.groups
      R1076.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1076.weights by decide +kernel]
        exact R1076.endpoints_ok) (sorted_of_strict _ R1076.strict)

theorem row1077 : RowHistogram (V2K14MovingAffine08.part6[5]) := by
  let r := V2K14MovingAffine08.part6[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1077.groups R1077.strict
  · rw [show r.sourceIndex = 1108 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1077.tape R1077.word (explicit_masks _) R1077.groups
      R1077.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1077.weights by decide +kernel]
        exact R1077.endpoints_ok) (sorted_of_strict _ R1077.strict)

theorem row1078 : RowHistogram (V2K14MovingAffine08.part6[6]) := by
  let r := V2K14MovingAffine08.part6[6]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1078.groups R1078.strict
  · rw [show r.sourceIndex = 1109 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1078.tape R1078.word (explicit_masks _) R1078.groups
      R1078.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1078.weights by decide +kernel]
        exact R1078.endpoints_ok) (sorted_of_strict _ R1078.strict)

theorem row1079 : RowHistogram (V2K14MovingAffine08.part6[7]) := by
  let r := V2K14MovingAffine08.part6[7]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1079.groups R1079.strict
  · rw [show r.sourceIndex = 1110 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1079.tape R1079.word (explicit_masks _) R1079.groups
      R1079.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1079.weights by decide +kernel]
        exact R1079.endpoints_ok) (sorted_of_strict _ R1079.strict)

theorem V2K14GroupRows134_covered : ∀ r ∈ V2K14MovingAffine08.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1072
  · exact row1073
  · exact row1074
  · exact row1075
  · exact row1076
  · exact row1077
  · exact row1078
  · exact row1079

end DistinctCycleLengths.V2K14Moving.GroupChecks
