module
public import DistinctCycleLengths.V2K14MovingAffine09
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1240
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence1241
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1242
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1243
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1244
public import DistinctCycleLengths.V2K14Shape23
public import DistinctCycleLengths.V2K14GroupEvidence1245
public import DistinctCycleLengths.V2K14Shape36
public import DistinctCycleLengths.V2K14GroupEvidence1246
public import DistinctCycleLengths.V2K14GroupEvidence1247

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1240 : RowHistogram (V2K14MovingAffine09.part11[0]) := by
  let r := V2K14MovingAffine09.part11[0]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1240.groups R1240.strict
  · rw [show r.sourceIndex = 1271 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1240.tape R1240.word (explicit_masks _) R1240.groups
      R1240.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1240.weights by decide +kernel]
        exact R1240.endpoints_ok) (sorted_of_strict _ R1240.strict)

theorem row1241 : RowHistogram (V2K14MovingAffine09.part11[1]) := by
  let r := V2K14MovingAffine09.part11[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1241.groups R1241.strict
  · rw [show r.sourceIndex = 1272 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1241.tape R1241.word (explicit_masks _) R1241.groups
      R1241.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1241.weights by decide +kernel]
        exact R1241.endpoints_ok) (sorted_of_strict _ R1241.strict)

theorem row1242 : RowHistogram (V2K14MovingAffine09.part11[2]) := by
  let r := V2K14MovingAffine09.part11[2]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1242.groups R1242.strict
  · rw [show r.sourceIndex = 1273 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1242.tape R1242.word (explicit_masks _) R1242.groups
      R1242.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1242.weights by decide +kernel]
        exact R1242.endpoints_ok) (sorted_of_strict _ R1242.strict)

theorem row1243 : RowHistogram (V2K14MovingAffine09.part11[3]) := by
  let r := V2K14MovingAffine09.part11[3]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1243.groups R1243.strict
  · rw [show r.sourceIndex = 1274 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1243.tape R1243.word (explicit_masks _) R1243.groups
      R1243.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1243.weights by decide +kernel]
        exact R1243.endpoints_ok) (sorted_of_strict _ R1243.strict)

theorem row1244 : RowHistogram (V2K14MovingAffine09.part11[4]) := by
  let r := V2K14MovingAffine09.part11[4]
  let s := Spectra.shape95
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1244.groups R1244.strict
  · rw [show r.sourceIndex = 1275 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1244.tape R1244.word (explicit_masks _) R1244.groups
      R1244.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1244.weights by decide +kernel]
        exact R1244.endpoints_ok) (sorted_of_strict _ R1244.strict)

theorem row1245 : RowHistogram (V2K14MovingAffine09.part11[5]) := by
  let r := V2K14MovingAffine09.part11[5]
  let s := Spectra.shape146
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1245.groups R1245.strict
  · rw [show r.sourceIndex = 1276 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1245.tape R1245.word (explicit_masks _) R1245.groups
      R1245.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1245.weights by decide +kernel]
        exact R1245.endpoints_ok) (sorted_of_strict _ R1245.strict)

theorem row1246 : RowHistogram (V2K14MovingAffine09.part11[6]) := by
  let r := V2K14MovingAffine09.part11[6]
  let s := Spectra.shape146
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1246.groups R1246.strict
  · rw [show r.sourceIndex = 1277 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1246.tape R1246.word (explicit_masks _) R1246.groups
      R1246.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1246.weights by decide +kernel]
        exact R1246.endpoints_ok) (sorted_of_strict _ R1246.strict)

theorem row1247 : RowHistogram (V2K14MovingAffine09.part11[7]) := by
  let r := V2K14MovingAffine09.part11[7]
  let s := Spectra.shape70
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1247.groups R1247.strict
  · rw [show r.sourceIndex = 1278 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1247.tape R1247.word (explicit_masks _) R1247.groups
      R1247.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1247.weights by decide +kernel]
        exact R1247.endpoints_ok) (sorted_of_strict _ R1247.strict)

theorem V2K14GroupRows155_covered : ∀ r ∈ V2K14MovingAffine09.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1240
  · exact row1241
  · exact row1242
  · exact row1243
  · exact row1244
  · exact row1245
  · exact row1246
  · exact row1247

end DistinctCycleLengths.V2K14Moving.GroupChecks
