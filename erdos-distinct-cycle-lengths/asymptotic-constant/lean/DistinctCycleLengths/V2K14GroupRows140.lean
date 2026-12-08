module
public import DistinctCycleLengths.V2K14MovingAffine08
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1120
public import DistinctCycleLengths.V2K14Shape35
public import DistinctCycleLengths.V2K14GroupEvidence1121
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence1122
public import DistinctCycleLengths.V2K14GroupEvidence1123
public import DistinctCycleLengths.V2K14Shape30
public import DistinctCycleLengths.V2K14GroupEvidence1124
public import DistinctCycleLengths.V2K14Shape34
public import DistinctCycleLengths.V2K14GroupEvidence1125
public import DistinctCycleLengths.V2K14GroupEvidence1126
public import DistinctCycleLengths.V2K14GroupEvidence1127
public import DistinctCycleLengths.V2K14Shape11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1120 : RowHistogram (V2K14MovingAffine08.part12[0]) := by
  let r := V2K14MovingAffine08.part12[0]
  let s := Spectra.shape143
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1120.groups R1120.strict
  · rw [show r.sourceIndex = 1151 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1120.tape R1120.word (explicit_masks _) R1120.groups
      R1120.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1120.weights by decide +kernel]
        exact R1120.endpoints_ok) (sorted_of_strict _ R1120.strict)

theorem row1121 : RowHistogram (V2K14MovingAffine08.part12[1]) := by
  let r := V2K14MovingAffine08.part12[1]
  let s := Spectra.shape106
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1121.groups R1121.strict
  · rw [show r.sourceIndex = 1152 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1121.tape R1121.word (explicit_masks _) R1121.groups
      R1121.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1121.weights by decide +kernel]
        exact R1121.endpoints_ok) (sorted_of_strict _ R1121.strict)

theorem row1122 : RowHistogram (V2K14MovingAffine08.part12[2]) := by
  let r := V2K14MovingAffine08.part12[2]
  let s := Spectra.shape106
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1122.groups R1122.strict
  · rw [show r.sourceIndex = 1153 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1122.tape R1122.word (explicit_masks _) R1122.groups
      R1122.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1122.weights by decide +kernel]
        exact R1122.endpoints_ok) (sorted_of_strict _ R1122.strict)

theorem row1123 : RowHistogram (V2K14MovingAffine08.part12[3]) := by
  let r := V2K14MovingAffine08.part12[3]
  let s := Spectra.shape122
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1123.groups R1123.strict
  · rw [show r.sourceIndex = 1154 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1123.tape R1123.word (explicit_masks _) R1123.groups
      R1123.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1123.weights by decide +kernel]
        exact R1123.endpoints_ok) (sorted_of_strict _ R1123.strict)

theorem row1124 : RowHistogram (V2K14MovingAffine08.part12[4]) := by
  let r := V2K14MovingAffine08.part12[4]
  let s := Spectra.shape138
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1124.groups R1124.strict
  · rw [show r.sourceIndex = 1155 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R1124.tape R1124.word (explicit_masks _) R1124.groups
      R1124.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1124.weights by decide +kernel]
        exact R1124.endpoints_ok) (sorted_of_strict _ R1124.strict)

theorem row1125 : RowHistogram (V2K14MovingAffine08.part12[5]) := by
  let r := V2K14MovingAffine08.part12[5]
  let s := Spectra.shape120
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1125.groups R1125.strict
  · rw [show r.sourceIndex = 1156 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1125.tape R1125.word (explicit_masks _) R1125.groups
      R1125.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1125.weights by decide +kernel]
        exact R1125.endpoints_ok) (sorted_of_strict _ R1125.strict)

theorem row1126 : RowHistogram (V2K14MovingAffine08.part12[6]) := by
  let r := V2K14MovingAffine08.part12[6]
  let s := Spectra.shape107
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1126.groups R1126.strict
  · rw [show r.sourceIndex = 1157 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1126.tape R1126.word (explicit_masks _) R1126.groups
      R1126.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1126.weights by decide +kernel]
        exact R1126.endpoints_ok) (sorted_of_strict _ R1126.strict)

theorem row1127 : RowHistogram (V2K14MovingAffine08.part12[7]) := by
  let r := V2K14MovingAffine08.part12[7]
  let s := Spectra.shape45
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1127.groups R1127.strict
  · rw [show r.sourceIndex = 1158 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1127.tape R1127.word (explicit_masks _) R1127.groups
      R1127.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1127.weights by decide +kernel]
        exact R1127.endpoints_ok) (sorted_of_strict _ R1127.strict)

theorem V2K14GroupRows140_covered : ∀ r ∈ V2K14MovingAffine08.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1120
  · exact row1121
  · exact row1122
  · exact row1123
  · exact row1124
  · exact row1125
  · exact row1126
  · exact row1127

end DistinctCycleLengths.V2K14Moving.GroupChecks
