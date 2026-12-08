module
public import DistinctCycleLengths.V2K14MovingAffine09
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1192
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1193
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1194
public import DistinctCycleLengths.V2K14GroupEvidence1195
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence1196
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence1197
public import DistinctCycleLengths.V2K14GroupEvidence1198
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1199

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1192 : RowHistogram (V2K14MovingAffine09.part5[0]) := by
  let r := V2K14MovingAffine09.part5[0]
  let s := Spectra.shape71
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1192.groups R1192.strict
  · rw [show r.sourceIndex = 1223 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1192.tape R1192.word (explicit_masks _) R1192.groups
      R1192.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1192.weights by decide +kernel]
        exact R1192.endpoints_ok) (sorted_of_strict _ R1192.strict)

theorem row1193 : RowHistogram (V2K14MovingAffine09.part5[1]) := by
  let r := V2K14MovingAffine09.part5[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1193.groups R1193.strict
  · rw [show r.sourceIndex = 1224 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1193.tape R1193.word (explicit_masks _) R1193.groups
      R1193.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1193.weights by decide +kernel]
        exact R1193.endpoints_ok) (sorted_of_strict _ R1193.strict)

theorem row1194 : RowHistogram (V2K14MovingAffine09.part5[2]) := by
  let r := V2K14MovingAffine09.part5[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1194.groups R1194.strict
  · rw [show r.sourceIndex = 1225 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1194.tape R1194.word (explicit_masks _) R1194.groups
      R1194.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1194.weights by decide +kernel]
        exact R1194.endpoints_ok) (sorted_of_strict _ R1194.strict)

theorem row1195 : RowHistogram (V2K14MovingAffine09.part5[3]) := by
  let r := V2K14MovingAffine09.part5[3]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1195.groups R1195.strict
  · rw [show r.sourceIndex = 1226 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1195.tape R1195.word (explicit_masks _) R1195.groups
      R1195.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1195.weights by decide +kernel]
        exact R1195.endpoints_ok) (sorted_of_strict _ R1195.strict)

theorem row1196 : RowHistogram (V2K14MovingAffine09.part5[4]) := by
  let r := V2K14MovingAffine09.part5[4]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1196.groups R1196.strict
  · rw [show r.sourceIndex = 1227 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R1196.tape R1196.word (explicit_masks _) R1196.groups
      R1196.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1196.weights by decide +kernel]
        exact R1196.endpoints_ok) (sorted_of_strict _ R1196.strict)

theorem row1197 : RowHistogram (V2K14MovingAffine09.part5[5]) := by
  let r := V2K14MovingAffine09.part5[5]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1197.groups R1197.strict
  · rw [show r.sourceIndex = 1228 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R1197.tape R1197.word (explicit_masks _) R1197.groups
      R1197.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1197.weights by decide +kernel]
        exact R1197.endpoints_ok) (sorted_of_strict _ R1197.strict)

theorem row1198 : RowHistogram (V2K14MovingAffine09.part5[6]) := by
  let r := V2K14MovingAffine09.part5[6]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1198.groups R1198.strict
  · rw [show r.sourceIndex = 1229 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1198.tape R1198.word (explicit_masks _) R1198.groups
      R1198.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1198.weights by decide +kernel]
        exact R1198.endpoints_ok) (sorted_of_strict _ R1198.strict)

theorem row1199 : RowHistogram (V2K14MovingAffine09.part5[7]) := by
  let r := V2K14MovingAffine09.part5[7]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1199.groups R1199.strict
  · rw [show r.sourceIndex = 1230 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1199.tape R1199.word (explicit_masks _) R1199.groups
      R1199.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1199.weights by decide +kernel]
        exact R1199.endpoints_ok) (sorted_of_strict _ R1199.strict)

theorem V2K14GroupRows149_covered : ∀ r ∈ V2K14MovingAffine09.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1192
  · exact row1193
  · exact row1194
  · exact row1195
  · exact row1196
  · exact row1197
  · exact row1198
  · exact row1199

end DistinctCycleLengths.V2K14Moving.GroupChecks
