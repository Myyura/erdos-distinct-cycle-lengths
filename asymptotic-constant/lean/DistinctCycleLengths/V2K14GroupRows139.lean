module
public import DistinctCycleLengths.V2K14MovingAffine08
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1112
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence1113
public import DistinctCycleLengths.V2K14GroupEvidence1114
public import DistinctCycleLengths.V2K14Shape06
public import DistinctCycleLengths.V2K14GroupEvidence1115
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence1116
public import DistinctCycleLengths.V2K14GroupEvidence1117
public import DistinctCycleLengths.V2K14GroupEvidence1118
public import DistinctCycleLengths.V2K14Shape10
public import DistinctCycleLengths.V2K14GroupEvidence1119

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1112 : RowHistogram (V2K14MovingAffine08.part11[0]) := by
  let r := V2K14MovingAffine08.part11[0]
  let s := Spectra.shape107
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1112.groups R1112.strict
  · rw [show r.sourceIndex = 1143 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1112.tape R1112.word (explicit_masks _) R1112.groups
      R1112.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1112.weights by decide +kernel]
        exact R1112.endpoints_ok) (sorted_of_strict _ R1112.strict)

theorem row1113 : RowHistogram (V2K14MovingAffine08.part11[1]) := by
  let r := V2K14MovingAffine08.part11[1]
  let s := Spectra.shape107
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1113.groups R1113.strict
  · rw [show r.sourceIndex = 1144 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1113.tape R1113.word (explicit_masks _) R1113.groups
      R1113.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1113.weights by decide +kernel]
        exact R1113.endpoints_ok) (sorted_of_strict _ R1113.strict)

theorem row1114 : RowHistogram (V2K14MovingAffine08.part11[2]) := by
  let r := V2K14MovingAffine08.part11[2]
  let s := Spectra.shape25
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1114.groups R1114.strict
  · rw [show r.sourceIndex = 1145 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1114.tape R1114.word (explicit_masks _) R1114.groups
      R1114.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1114.weights by decide +kernel]
        exact R1114.endpoints_ok) (sorted_of_strict _ R1114.strict)

theorem row1115 : RowHistogram (V2K14MovingAffine08.part11[3]) := by
  let r := V2K14MovingAffine08.part11[3]
  let s := Spectra.shape124
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1115.groups R1115.strict
  · rw [show r.sourceIndex = 1146 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1115.tape R1115.word (explicit_masks _) R1115.groups
      R1115.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1115.weights by decide +kernel]
        exact R1115.endpoints_ok) (sorted_of_strict _ R1115.strict)

theorem row1116 : RowHistogram (V2K14MovingAffine08.part11[4]) := by
  let r := V2K14MovingAffine08.part11[4]
  let s := Spectra.shape106
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1116.groups R1116.strict
  · rw [show r.sourceIndex = 1147 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1116.tape R1116.word (explicit_masks _) R1116.groups
      R1116.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1116.weights by decide +kernel]
        exact R1116.endpoints_ok) (sorted_of_strict _ R1116.strict)

theorem row1117 : RowHistogram (V2K14MovingAffine08.part11[5]) := by
  let r := V2K14MovingAffine08.part11[5]
  let s := Spectra.shape126
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1117.groups R1117.strict
  · rw [show r.sourceIndex = 1148 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1117.tape R1117.word (explicit_masks _) R1117.groups
      R1117.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1117.weights by decide +kernel]
        exact R1117.endpoints_ok) (sorted_of_strict _ R1117.strict)

theorem row1118 : RowHistogram (V2K14MovingAffine08.part11[6]) := by
  let r := V2K14MovingAffine08.part11[6]
  let s := Spectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1118.groups R1118.strict
  · rw [show r.sourceIndex = 1149 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1118.tape R1118.word (explicit_masks _) R1118.groups
      R1118.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1118.weights by decide +kernel]
        exact R1118.endpoints_ok) (sorted_of_strict _ R1118.strict)

theorem row1119 : RowHistogram (V2K14MovingAffine08.part11[7]) := by
  let r := V2K14MovingAffine08.part11[7]
  let s := Spectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1119.groups R1119.strict
  · rw [show r.sourceIndex = 1150 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1119.tape R1119.word (explicit_masks _) R1119.groups
      R1119.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1119.weights by decide +kernel]
        exact R1119.endpoints_ok) (sorted_of_strict _ R1119.strict)

theorem V2K14GroupRows139_covered : ∀ r ∈ V2K14MovingAffine08.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1112
  · exact row1113
  · exact row1114
  · exact row1115
  · exact row1116
  · exact row1117
  · exact row1118
  · exact row1119

end DistinctCycleLengths.V2K14Moving.GroupChecks
