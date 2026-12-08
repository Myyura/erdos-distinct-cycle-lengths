module
public import DistinctCycleLengths.V2K14MovingAffine08
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1040
public import DistinctCycleLengths.V2K14Shape16
public import DistinctCycleLengths.V2K14GroupEvidence1041
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1042
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1043
public import DistinctCycleLengths.V2K14GroupEvidence1044
public import DistinctCycleLengths.V2K14GroupEvidence1045
public import DistinctCycleLengths.V2K14GroupEvidence1046
public import DistinctCycleLengths.V2K14GroupEvidence1047
public import DistinctCycleLengths.V2K14Shape28

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1040 : RowHistogram (V2K14MovingAffine08.part2[0]) := by
  let r := V2K14MovingAffine08.part2[0]
  let s := Spectra.shape66
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1040.groups R1040.strict
  · rw [show r.sourceIndex = 1071 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1040.tape R1040.word (explicit_masks _) R1040.groups
      R1040.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1040.weights by decide +kernel]
        exact R1040.endpoints_ok) (sorted_of_strict _ R1040.strict)

theorem row1041 : RowHistogram (V2K14MovingAffine08.part2[1]) := by
  let r := V2K14MovingAffine08.part2[1]
  let s := Spectra.shape116
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1041.groups R1041.strict
  · rw [show r.sourceIndex = 1072 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1041.tape R1041.word (explicit_masks _) R1041.groups
      R1041.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1041.weights by decide +kernel]
        exact R1041.endpoints_ok) (sorted_of_strict _ R1041.strict)

theorem row1042 : RowHistogram (V2K14MovingAffine08.part2[2]) := by
  let r := V2K14MovingAffine08.part2[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1042.groups R1042.strict
  · rw [show r.sourceIndex = 1073 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1042.tape R1042.word (explicit_masks _) R1042.groups
      R1042.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1042.weights by decide +kernel]
        exact R1042.endpoints_ok) (sorted_of_strict _ R1042.strict)

theorem row1043 : RowHistogram (V2K14MovingAffine08.part2[3]) := by
  let r := V2K14MovingAffine08.part2[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1043.groups R1043.strict
  · rw [show r.sourceIndex = 1074 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1043.tape R1043.word (explicit_masks _) R1043.groups
      R1043.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1043.weights by decide +kernel]
        exact R1043.endpoints_ok) (sorted_of_strict _ R1043.strict)

theorem row1044 : RowHistogram (V2K14MovingAffine08.part2[4]) := by
  let r := V2K14MovingAffine08.part2[4]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1044.groups R1044.strict
  · rw [show r.sourceIndex = 1075 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1044.tape R1044.word (explicit_masks _) R1044.groups
      R1044.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1044.weights by decide +kernel]
        exact R1044.endpoints_ok) (sorted_of_strict _ R1044.strict)

theorem row1045 : RowHistogram (V2K14MovingAffine08.part2[5]) := by
  let r := V2K14MovingAffine08.part2[5]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1045.groups R1045.strict
  · rw [show r.sourceIndex = 1076 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1045.tape R1045.word (explicit_masks _) R1045.groups
      R1045.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1045.weights by decide +kernel]
        exact R1045.endpoints_ok) (sorted_of_strict _ R1045.strict)

theorem row1046 : RowHistogram (V2K14MovingAffine08.part2[6]) := by
  let r := V2K14MovingAffine08.part2[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1046.groups R1046.strict
  · rw [show r.sourceIndex = 1077 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1046.tape R1046.word (explicit_masks _) R1046.groups
      R1046.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1046.weights by decide +kernel]
        exact R1046.endpoints_ok) (sorted_of_strict _ R1046.strict)

theorem row1047 : RowHistogram (V2K14MovingAffine08.part2[7]) := by
  let r := V2K14MovingAffine08.part2[7]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1047.groups R1047.strict
  · rw [show r.sourceIndex = 1078 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1047.tape R1047.word (explicit_masks _) R1047.groups
      R1047.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1047.weights by decide +kernel]
        exact R1047.endpoints_ok) (sorted_of_strict _ R1047.strict)

theorem V2K14GroupRows130_covered : ∀ r ∈ V2K14MovingAffine08.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1040
  · exact row1041
  · exact row1042
  · exact row1043
  · exact row1044
  · exact row1045
  · exact row1046
  · exact row1047

end DistinctCycleLengths.V2K14Moving.GroupChecks
