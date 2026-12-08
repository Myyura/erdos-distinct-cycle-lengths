module
public import DistinctCycleLengths.V2K14MovingAffine09
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1232
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1233
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1234
public import DistinctCycleLengths.V2K14GroupEvidence1235
public import DistinctCycleLengths.V2K14GroupEvidence1236
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1237
public import DistinctCycleLengths.V2K14GroupEvidence1238
public import DistinctCycleLengths.V2K14GroupEvidence1239

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1232 : RowHistogram (V2K14MovingAffine09.part10[0]) := by
  let r := V2K14MovingAffine09.part10[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1232.groups R1232.strict
  · rw [show r.sourceIndex = 1263 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1232.tape R1232.word (explicit_masks _) R1232.groups
      R1232.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1232.weights by decide +kernel]
        exact R1232.endpoints_ok) (sorted_of_strict _ R1232.strict)

theorem row1233 : RowHistogram (V2K14MovingAffine09.part10[1]) := by
  let r := V2K14MovingAffine09.part10[1]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1233.groups R1233.strict
  · rw [show r.sourceIndex = 1264 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1233.tape R1233.word (explicit_masks _) R1233.groups
      R1233.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1233.weights by decide +kernel]
        exact R1233.endpoints_ok) (sorted_of_strict _ R1233.strict)

theorem row1234 : RowHistogram (V2K14MovingAffine09.part10[2]) := by
  let r := V2K14MovingAffine09.part10[2]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1234.groups R1234.strict
  · rw [show r.sourceIndex = 1265 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1234.tape R1234.word (explicit_masks _) R1234.groups
      R1234.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1234.weights by decide +kernel]
        exact R1234.endpoints_ok) (sorted_of_strict _ R1234.strict)

theorem row1235 : RowHistogram (V2K14MovingAffine09.part10[3]) := by
  let r := V2K14MovingAffine09.part10[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1235.groups R1235.strict
  · rw [show r.sourceIndex = 1266 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1235.tape R1235.word (explicit_masks _) R1235.groups
      R1235.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1235.weights by decide +kernel]
        exact R1235.endpoints_ok) (sorted_of_strict _ R1235.strict)

theorem row1236 : RowHistogram (V2K14MovingAffine09.part10[4]) := by
  let r := V2K14MovingAffine09.part10[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1236.groups R1236.strict
  · rw [show r.sourceIndex = 1267 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1236.tape R1236.word (explicit_masks _) R1236.groups
      R1236.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1236.weights by decide +kernel]
        exact R1236.endpoints_ok) (sorted_of_strict _ R1236.strict)

theorem row1237 : RowHistogram (V2K14MovingAffine09.part10[5]) := by
  let r := V2K14MovingAffine09.part10[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1237.groups R1237.strict
  · rw [show r.sourceIndex = 1268 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1237.tape R1237.word (explicit_masks _) R1237.groups
      R1237.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1237.weights by decide +kernel]
        exact R1237.endpoints_ok) (sorted_of_strict _ R1237.strict)

theorem row1238 : RowHistogram (V2K14MovingAffine09.part10[6]) := by
  let r := V2K14MovingAffine09.part10[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1238.groups R1238.strict
  · rw [show r.sourceIndex = 1269 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1238.tape R1238.word (explicit_masks _) R1238.groups
      R1238.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1238.weights by decide +kernel]
        exact R1238.endpoints_ok) (sorted_of_strict _ R1238.strict)

theorem row1239 : RowHistogram (V2K14MovingAffine09.part10[7]) := by
  let r := V2K14MovingAffine09.part10[7]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1239.groups R1239.strict
  · rw [show r.sourceIndex = 1270 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1239.tape R1239.word (explicit_masks _) R1239.groups
      R1239.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1239.weights by decide +kernel]
        exact R1239.endpoints_ok) (sorted_of_strict _ R1239.strict)

theorem V2K14GroupRows154_covered : ∀ r ∈ V2K14MovingAffine09.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1232
  · exact row1233
  · exact row1234
  · exact row1235
  · exact row1236
  · exact row1237
  · exact row1238
  · exact row1239

end DistinctCycleLengths.V2K14Moving.GroupChecks
