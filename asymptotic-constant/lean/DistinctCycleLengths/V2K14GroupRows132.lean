module
public import DistinctCycleLengths.V2K14MovingAffine08
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1056
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence1057
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1058
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1059
public import DistinctCycleLengths.V2K14GroupEvidence1060
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1061
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1062
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1063

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1056 : RowHistogram (V2K14MovingAffine08.part4[0]) := by
  let r := V2K14MovingAffine08.part4[0]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1056.groups R1056.strict
  · rw [show r.sourceIndex = 1087 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1056.tape R1056.word (explicit_masks _) R1056.groups
      R1056.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1056.weights by decide +kernel]
        exact R1056.endpoints_ok) (sorted_of_strict _ R1056.strict)

theorem row1057 : RowHistogram (V2K14MovingAffine08.part4[1]) := by
  let r := V2K14MovingAffine08.part4[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1057.groups R1057.strict
  · rw [show r.sourceIndex = 1088 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1057.tape R1057.word (explicit_masks _) R1057.groups
      R1057.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1057.weights by decide +kernel]
        exact R1057.endpoints_ok) (sorted_of_strict _ R1057.strict)

theorem row1058 : RowHistogram (V2K14MovingAffine08.part4[2]) := by
  let r := V2K14MovingAffine08.part4[2]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1058.groups R1058.strict
  · rw [show r.sourceIndex = 1089 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1058.tape R1058.word (explicit_masks _) R1058.groups
      R1058.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1058.weights by decide +kernel]
        exact R1058.endpoints_ok) (sorted_of_strict _ R1058.strict)

theorem row1059 : RowHistogram (V2K14MovingAffine08.part4[3]) := by
  let r := V2K14MovingAffine08.part4[3]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1059.groups R1059.strict
  · rw [show r.sourceIndex = 1090 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1059.tape R1059.word (explicit_masks _) R1059.groups
      R1059.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1059.weights by decide +kernel]
        exact R1059.endpoints_ok) (sorted_of_strict _ R1059.strict)

theorem row1060 : RowHistogram (V2K14MovingAffine08.part4[4]) := by
  let r := V2K14MovingAffine08.part4[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1060.groups R1060.strict
  · rw [show r.sourceIndex = 1091 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1060.tape R1060.word (explicit_masks _) R1060.groups
      R1060.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1060.weights by decide +kernel]
        exact R1060.endpoints_ok) (sorted_of_strict _ R1060.strict)

theorem row1061 : RowHistogram (V2K14MovingAffine08.part4[5]) := by
  let r := V2K14MovingAffine08.part4[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1061.groups R1061.strict
  · rw [show r.sourceIndex = 1092 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1061.tape R1061.word (explicit_masks _) R1061.groups
      R1061.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1061.weights by decide +kernel]
        exact R1061.endpoints_ok) (sorted_of_strict _ R1061.strict)

theorem row1062 : RowHistogram (V2K14MovingAffine08.part4[6]) := by
  let r := V2K14MovingAffine08.part4[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1062.groups R1062.strict
  · rw [show r.sourceIndex = 1093 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1062.tape R1062.word (explicit_masks _) R1062.groups
      R1062.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1062.weights by decide +kernel]
        exact R1062.endpoints_ok) (sorted_of_strict _ R1062.strict)

theorem row1063 : RowHistogram (V2K14MovingAffine08.part4[7]) := by
  let r := V2K14MovingAffine08.part4[7]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1063.groups R1063.strict
  · rw [show r.sourceIndex = 1094 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1063.tape R1063.word (explicit_masks _) R1063.groups
      R1063.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1063.weights by decide +kernel]
        exact R1063.endpoints_ok) (sorted_of_strict _ R1063.strict)

theorem V2K14GroupRows132_covered : ∀ r ∈ V2K14MovingAffine08.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1056
  · exact row1057
  · exact row1058
  · exact row1059
  · exact row1060
  · exact row1061
  · exact row1062
  · exact row1063

end DistinctCycleLengths.V2K14Moving.GroupChecks
