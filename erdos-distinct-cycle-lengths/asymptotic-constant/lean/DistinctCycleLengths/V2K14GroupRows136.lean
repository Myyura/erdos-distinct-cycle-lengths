module
public import DistinctCycleLengths.V2K14MovingAffine08
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1088
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1089
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1090
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1091
public import DistinctCycleLengths.V2K14GroupEvidence1092
public import DistinctCycleLengths.V2K14GroupEvidence1093
public import DistinctCycleLengths.V2K14Shape21
public import DistinctCycleLengths.V2K14GroupEvidence1094
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence1095

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1088 : RowHistogram (V2K14MovingAffine08.part8[0]) := by
  let r := V2K14MovingAffine08.part8[0]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1088.groups R1088.strict
  · rw [show r.sourceIndex = 1119 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1088.tape R1088.word (explicit_masks _) R1088.groups
      R1088.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1088.weights by decide +kernel]
        exact R1088.endpoints_ok) (sorted_of_strict _ R1088.strict)

theorem row1089 : RowHistogram (V2K14MovingAffine08.part8[1]) := by
  let r := V2K14MovingAffine08.part8[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1089.groups R1089.strict
  · rw [show r.sourceIndex = 1120 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1089.tape R1089.word (explicit_masks _) R1089.groups
      R1089.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1089.weights by decide +kernel]
        exact R1089.endpoints_ok) (sorted_of_strict _ R1089.strict)

theorem row1090 : RowHistogram (V2K14MovingAffine08.part8[2]) := by
  let r := V2K14MovingAffine08.part8[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1090.groups R1090.strict
  · rw [show r.sourceIndex = 1121 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1090.tape R1090.word (explicit_masks _) R1090.groups
      R1090.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1090.weights by decide +kernel]
        exact R1090.endpoints_ok) (sorted_of_strict _ R1090.strict)

theorem row1091 : RowHistogram (V2K14MovingAffine08.part8[3]) := by
  let r := V2K14MovingAffine08.part8[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1091.groups R1091.strict
  · rw [show r.sourceIndex = 1122 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1091.tape R1091.word (explicit_masks _) R1091.groups
      R1091.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1091.weights by decide +kernel]
        exact R1091.endpoints_ok) (sorted_of_strict _ R1091.strict)

theorem row1092 : RowHistogram (V2K14MovingAffine08.part8[4]) := by
  let r := V2K14MovingAffine08.part8[4]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1092.groups R1092.strict
  · rw [show r.sourceIndex = 1123 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1092.tape R1092.word (explicit_masks _) R1092.groups
      R1092.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1092.weights by decide +kernel]
        exact R1092.endpoints_ok) (sorted_of_strict _ R1092.strict)

theorem row1093 : RowHistogram (V2K14MovingAffine08.part8[5]) := by
  let r := V2K14MovingAffine08.part8[5]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1093.groups R1093.strict
  · rw [show r.sourceIndex = 1124 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1093.tape R1093.word (explicit_masks _) R1093.groups
      R1093.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1093.weights by decide +kernel]
        exact R1093.endpoints_ok) (sorted_of_strict _ R1093.strict)

theorem row1094 : RowHistogram (V2K14MovingAffine08.part8[6]) := by
  let r := V2K14MovingAffine08.part8[6]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1094.groups R1094.strict
  · rw [show r.sourceIndex = 1125 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1094.tape R1094.word (explicit_masks _) R1094.groups
      R1094.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1094.weights by decide +kernel]
        exact R1094.endpoints_ok) (sorted_of_strict _ R1094.strict)

theorem row1095 : RowHistogram (V2K14MovingAffine08.part8[7]) := by
  let r := V2K14MovingAffine08.part8[7]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1095.groups R1095.strict
  · rw [show r.sourceIndex = 1126 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1095.tape R1095.word (explicit_masks _) R1095.groups
      R1095.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1095.weights by decide +kernel]
        exact R1095.endpoints_ok) (sorted_of_strict _ R1095.strict)

theorem V2K14GroupRows136_covered : ∀ r ∈ V2K14MovingAffine08.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1088
  · exact row1089
  · exact row1090
  · exact row1091
  · exact row1092
  · exact row1093
  · exact row1094
  · exact row1095

end DistinctCycleLengths.V2K14Moving.GroupChecks
