module
public import DistinctCycleLengths.V2K14MovingAffine08
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1128
public import DistinctCycleLengths.V2K14Shape10
public import DistinctCycleLengths.V2K14GroupEvidence1129
public import DistinctCycleLengths.V2K14Shape06
public import DistinctCycleLengths.V2K14GroupEvidence1130
public import DistinctCycleLengths.V2K14GroupEvidence1131
public import DistinctCycleLengths.V2K14GroupEvidence1132
public import DistinctCycleLengths.V2K14Shape34
public import DistinctCycleLengths.V2K14GroupEvidence1133
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence1134
public import DistinctCycleLengths.V2K14GroupEvidence1135
public import DistinctCycleLengths.V2K14Shape40

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1128 : RowHistogram (V2K14MovingAffine08.part13[0]) := by
  let r := V2K14MovingAffine08.part13[0]
  let s := Spectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1128.groups R1128.strict
  · rw [show r.sourceIndex = 1159 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1128.tape R1128.word (explicit_masks _) R1128.groups
      R1128.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1128.weights by decide +kernel]
        exact R1128.endpoints_ok) (sorted_of_strict _ R1128.strict)

theorem row1129 : RowHistogram (V2K14MovingAffine08.part13[1]) := by
  let r := V2K14MovingAffine08.part13[1]
  let s := Spectra.shape26
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1129.groups R1129.strict
  · rw [show r.sourceIndex = 1160 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1129.tape R1129.word (explicit_masks _) R1129.groups
      R1129.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1129.weights by decide +kernel]
        exact R1129.endpoints_ok) (sorted_of_strict _ R1129.strict)

theorem row1130 : RowHistogram (V2K14MovingAffine08.part13[2]) := by
  let r := V2K14MovingAffine08.part13[2]
  let s := Spectra.shape26
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1130.groups R1130.strict
  · rw [show r.sourceIndex = 1161 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1130.tape R1130.word (explicit_masks _) R1130.groups
      R1130.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1130.weights by decide +kernel]
        exact R1130.endpoints_ok) (sorted_of_strict _ R1130.strict)

theorem row1131 : RowHistogram (V2K14MovingAffine08.part13[3]) := by
  let r := V2K14MovingAffine08.part13[3]
  let s := Spectra.shape25
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1131.groups R1131.strict
  · rw [show r.sourceIndex = 1162 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1131.tape R1131.word (explicit_masks _) R1131.groups
      R1131.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1131.weights by decide +kernel]
        exact R1131.endpoints_ok) (sorted_of_strict _ R1131.strict)

theorem row1132 : RowHistogram (V2K14MovingAffine08.part13[4]) := by
  let r := V2K14MovingAffine08.part13[4]
  let s := Spectra.shape138
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1132.groups R1132.strict
  · rw [show r.sourceIndex = 1163 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R1132.tape R1132.word (explicit_masks _) R1132.groups
      R1132.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1132.weights by decide +kernel]
        exact R1132.endpoints_ok) (sorted_of_strict _ R1132.strict)

theorem row1133 : RowHistogram (V2K14MovingAffine08.part13[5]) := by
  let r := V2K14MovingAffine08.part13[5]
  let s := Spectra.shape83
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1133.groups R1133.strict
  · rw [show r.sourceIndex = 1164 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1133.tape R1133.word (explicit_masks _) R1133.groups
      R1133.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1133.weights by decide +kernel]
        exact R1133.endpoints_ok) (sorted_of_strict _ R1133.strict)

theorem row1134 : RowHistogram (V2K14MovingAffine08.part13[6]) := by
  let r := V2K14MovingAffine08.part13[6]
  let s := Spectra.shape83
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1134.groups R1134.strict
  · rw [show r.sourceIndex = 1165 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1134.tape R1134.word (explicit_masks _) R1134.groups
      R1134.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1134.weights by decide +kernel]
        exact R1134.endpoints_ok) (sorted_of_strict _ R1134.strict)

theorem row1135 : RowHistogram (V2K14MovingAffine08.part13[7]) := by
  let r := V2K14MovingAffine08.part13[7]
  let s := Spectra.shape161
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1135.groups R1135.strict
  · rw [show r.sourceIndex = 1166 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R1135.tape R1135.word (explicit_masks _) R1135.groups
      R1135.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1135.weights by decide +kernel]
        exact R1135.endpoints_ok) (sorted_of_strict _ R1135.strict)

theorem V2K14GroupRows141_covered : ∀ r ∈ V2K14MovingAffine08.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1128
  · exact row1129
  · exact row1130
  · exact row1131
  · exact row1132
  · exact row1133
  · exact row1134
  · exact row1135

end DistinctCycleLengths.V2K14Moving.GroupChecks
