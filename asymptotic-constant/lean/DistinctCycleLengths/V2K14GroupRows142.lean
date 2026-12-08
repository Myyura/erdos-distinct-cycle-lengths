module
public import DistinctCycleLengths.V2K14MovingAffine08
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1136
public import DistinctCycleLengths.V2K14Shape35
public import DistinctCycleLengths.V2K14GroupEvidence1137
public import DistinctCycleLengths.V2K14GroupEvidence1138
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence1139
public import DistinctCycleLengths.V2K14Shape11
public import DistinctCycleLengths.V2K14GroupEvidence1140
public import DistinctCycleLengths.V2K14GroupEvidence1141
public import DistinctCycleLengths.V2K14Shape06
public import DistinctCycleLengths.V2K14GroupEvidence1142
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence1143

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1136 : RowHistogram (V2K14MovingAffine08.part14[0]) := by
  let r := V2K14MovingAffine08.part14[0]
  let s := Spectra.shape143
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1136.groups R1136.strict
  · rw [show r.sourceIndex = 1167 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1136.tape R1136.word (explicit_masks _) R1136.groups
      R1136.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1136.weights by decide +kernel]
        exact R1136.endpoints_ok) (sorted_of_strict _ R1136.strict)

theorem row1137 : RowHistogram (V2K14MovingAffine08.part14[1]) := by
  let r := V2K14MovingAffine08.part14[1]
  let s := Spectra.shape143
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1137.groups R1137.strict
  · rw [show r.sourceIndex = 1168 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1137.tape R1137.word (explicit_masks _) R1137.groups
      R1137.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1137.weights by decide +kernel]
        exact R1137.endpoints_ok) (sorted_of_strict _ R1137.strict)

theorem row1138 : RowHistogram (V2K14MovingAffine08.part14[2]) := by
  let r := V2K14MovingAffine08.part14[2]
  let s := Spectra.shape126
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1138.groups R1138.strict
  · rw [show r.sourceIndex = 1169 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1138.tape R1138.word (explicit_masks _) R1138.groups
      R1138.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1138.weights by decide +kernel]
        exact R1138.endpoints_ok) (sorted_of_strict _ R1138.strict)

theorem row1139 : RowHistogram (V2K14MovingAffine08.part14[3]) := by
  let r := V2K14MovingAffine08.part14[3]
  let s := Spectra.shape45
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1139.groups R1139.strict
  · rw [show r.sourceIndex = 1170 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1139.tape R1139.word (explicit_masks _) R1139.groups
      R1139.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1139.weights by decide +kernel]
        exact R1139.endpoints_ok) (sorted_of_strict _ R1139.strict)

theorem row1140 : RowHistogram (V2K14MovingAffine08.part14[4]) := by
  let r := V2K14MovingAffine08.part14[4]
  let s := Spectra.shape45
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1140.groups R1140.strict
  · rw [show r.sourceIndex = 1171 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1140.tape R1140.word (explicit_masks _) R1140.groups
      R1140.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1140.weights by decide +kernel]
        exact R1140.endpoints_ok) (sorted_of_strict _ R1140.strict)

theorem row1141 : RowHistogram (V2K14MovingAffine08.part14[5]) := by
  let r := V2K14MovingAffine08.part14[5]
  let s := Spectra.shape26
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1141.groups R1141.strict
  · rw [show r.sourceIndex = 1172 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1141.tape R1141.word (explicit_masks _) R1141.groups
      R1141.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1141.weights by decide +kernel]
        exact R1141.endpoints_ok) (sorted_of_strict _ R1141.strict)

theorem row1142 : RowHistogram (V2K14MovingAffine08.part14[6]) := by
  let r := V2K14MovingAffine08.part14[6]
  let s := Spectra.shape159
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1142.groups R1142.strict
  · rw [show r.sourceIndex = 1173 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R1142.tape R1142.word (explicit_masks _) R1142.groups
      R1142.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1142.weights by decide +kernel]
        exact R1142.endpoints_ok) (sorted_of_strict _ R1142.strict)

theorem row1143 : RowHistogram (V2K14MovingAffine08.part14[7]) := by
  let r := V2K14MovingAffine08.part14[7]
  let s := Spectra.shape25
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1143.groups R1143.strict
  · rw [show r.sourceIndex = 1174 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1143.tape R1143.word (explicit_masks _) R1143.groups
      R1143.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1143.weights by decide +kernel]
        exact R1143.endpoints_ok) (sorted_of_strict _ R1143.strict)

theorem V2K14GroupRows142_covered : ∀ r ∈ V2K14MovingAffine08.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1136
  · exact row1137
  · exact row1138
  · exact row1139
  · exact row1140
  · exact row1141
  · exact row1142
  · exact row1143

end DistinctCycleLengths.V2K14Moving.GroupChecks
