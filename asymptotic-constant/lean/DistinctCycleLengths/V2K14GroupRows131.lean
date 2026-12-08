module
public import DistinctCycleLengths.V2K14MovingAffine08
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1048
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1049
public import DistinctCycleLengths.V2K14GroupEvidence1050
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1051
public import DistinctCycleLengths.V2K14GroupEvidence1052
public import DistinctCycleLengths.V2K14GroupEvidence1053
public import DistinctCycleLengths.V2K14Shape16
public import DistinctCycleLengths.V2K14GroupEvidence1054
public import DistinctCycleLengths.V2K14GroupEvidence1055
public import DistinctCycleLengths.V2K14Shape28

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1048 : RowHistogram (V2K14MovingAffine08.part3[0]) := by
  let r := V2K14MovingAffine08.part3[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1048.groups R1048.strict
  · rw [show r.sourceIndex = 1079 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1048.tape R1048.word (explicit_masks _) R1048.groups
      R1048.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1048.weights by decide +kernel]
        exact R1048.endpoints_ok) (sorted_of_strict _ R1048.strict)

theorem row1049 : RowHistogram (V2K14MovingAffine08.part3[1]) := by
  let r := V2K14MovingAffine08.part3[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1049.groups R1049.strict
  · rw [show r.sourceIndex = 1080 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1049.tape R1049.word (explicit_masks _) R1049.groups
      R1049.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1049.weights by decide +kernel]
        exact R1049.endpoints_ok) (sorted_of_strict _ R1049.strict)

theorem row1050 : RowHistogram (V2K14MovingAffine08.part3[2]) := by
  let r := V2K14MovingAffine08.part3[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1050.groups R1050.strict
  · rw [show r.sourceIndex = 1081 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1050.tape R1050.word (explicit_masks _) R1050.groups
      R1050.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1050.weights by decide +kernel]
        exact R1050.endpoints_ok) (sorted_of_strict _ R1050.strict)

theorem row1051 : RowHistogram (V2K14MovingAffine08.part3[3]) := by
  let r := V2K14MovingAffine08.part3[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1051.groups R1051.strict
  · rw [show r.sourceIndex = 1082 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1051.tape R1051.word (explicit_masks _) R1051.groups
      R1051.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1051.weights by decide +kernel]
        exact R1051.endpoints_ok) (sorted_of_strict _ R1051.strict)

theorem row1052 : RowHistogram (V2K14MovingAffine08.part3[4]) := by
  let r := V2K14MovingAffine08.part3[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1052.groups R1052.strict
  · rw [show r.sourceIndex = 1083 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1052.tape R1052.word (explicit_masks _) R1052.groups
      R1052.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1052.weights by decide +kernel]
        exact R1052.endpoints_ok) (sorted_of_strict _ R1052.strict)

theorem row1053 : RowHistogram (V2K14MovingAffine08.part3[5]) := by
  let r := V2K14MovingAffine08.part3[5]
  let s := Spectra.shape66
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1053.groups R1053.strict
  · rw [show r.sourceIndex = 1084 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1053.tape R1053.word (explicit_masks _) R1053.groups
      R1053.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1053.weights by decide +kernel]
        exact R1053.endpoints_ok) (sorted_of_strict _ R1053.strict)

theorem row1054 : RowHistogram (V2K14MovingAffine08.part3[6]) := by
  let r := V2K14MovingAffine08.part3[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1054.groups R1054.strict
  · rw [show r.sourceIndex = 1085 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1054.tape R1054.word (explicit_masks _) R1054.groups
      R1054.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1054.weights by decide +kernel]
        exact R1054.endpoints_ok) (sorted_of_strict _ R1054.strict)

theorem row1055 : RowHistogram (V2K14MovingAffine08.part3[7]) := by
  let r := V2K14MovingAffine08.part3[7]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1055.groups R1055.strict
  · rw [show r.sourceIndex = 1086 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1055.tape R1055.word (explicit_masks _) R1055.groups
      R1055.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1055.weights by decide +kernel]
        exact R1055.endpoints_ok) (sorted_of_strict _ R1055.strict)

theorem V2K14GroupRows131_covered : ∀ r ∈ V2K14MovingAffine08.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1048
  · exact row1049
  · exact row1050
  · exact row1051
  · exact row1052
  · exact row1053
  · exact row1054
  · exact row1055

end DistinctCycleLengths.V2K14Moving.GroupChecks
