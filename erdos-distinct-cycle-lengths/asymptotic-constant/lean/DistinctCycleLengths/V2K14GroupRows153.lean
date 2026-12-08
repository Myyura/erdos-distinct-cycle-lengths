module
public import DistinctCycleLengths.V2K14MovingAffine09
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1224
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence1225
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1226
public import DistinctCycleLengths.V2K14Shape40
public import DistinctCycleLengths.V2K14GroupEvidence1227
public import DistinctCycleLengths.V2K14GroupEvidence1228
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1229
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1230
public import DistinctCycleLengths.V2K14GroupEvidence1231

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1224 : RowHistogram (V2K14MovingAffine09.part9[0]) := by
  let r := V2K14MovingAffine09.part9[0]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1224.groups R1224.strict
  · rw [show r.sourceIndex = 1255 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1224.tape R1224.word (explicit_masks _) R1224.groups
      R1224.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1224.weights by decide +kernel]
        exact R1224.endpoints_ok) (sorted_of_strict _ R1224.strict)

theorem row1225 : RowHistogram (V2K14MovingAffine09.part9[1]) := by
  let r := V2K14MovingAffine09.part9[1]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1225.groups R1225.strict
  · rw [show r.sourceIndex = 1256 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1225.tape R1225.word (explicit_masks _) R1225.groups
      R1225.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1225.weights by decide +kernel]
        exact R1225.endpoints_ok) (sorted_of_strict _ R1225.strict)

theorem row1226 : RowHistogram (V2K14MovingAffine09.part9[2]) := by
  let r := V2K14MovingAffine09.part9[2]
  let s := Spectra.shape162
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1226.groups R1226.strict
  · rw [show r.sourceIndex = 1257 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R1226.tape R1226.word (explicit_masks _) R1226.groups
      R1226.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1226.weights by decide +kernel]
        exact R1226.endpoints_ok) (sorted_of_strict _ R1226.strict)

theorem row1227 : RowHistogram (V2K14MovingAffine09.part9[3]) := by
  let r := V2K14MovingAffine09.part9[3]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1227.groups R1227.strict
  · rw [show r.sourceIndex = 1258 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1227.tape R1227.word (explicit_masks _) R1227.groups
      R1227.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1227.weights by decide +kernel]
        exact R1227.endpoints_ok) (sorted_of_strict _ R1227.strict)

theorem row1228 : RowHistogram (V2K14MovingAffine09.part9[4]) := by
  let r := V2K14MovingAffine09.part9[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1228.groups R1228.strict
  · rw [show r.sourceIndex = 1259 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1228.tape R1228.word (explicit_masks _) R1228.groups
      R1228.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1228.weights by decide +kernel]
        exact R1228.endpoints_ok) (sorted_of_strict _ R1228.strict)

theorem row1229 : RowHistogram (V2K14MovingAffine09.part9[5]) := by
  let r := V2K14MovingAffine09.part9[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1229.groups R1229.strict
  · rw [show r.sourceIndex = 1260 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1229.tape R1229.word (explicit_masks _) R1229.groups
      R1229.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1229.weights by decide +kernel]
        exact R1229.endpoints_ok) (sorted_of_strict _ R1229.strict)

theorem row1230 : RowHistogram (V2K14MovingAffine09.part9[6]) := by
  let r := V2K14MovingAffine09.part9[6]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1230.groups R1230.strict
  · rw [show r.sourceIndex = 1261 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1230.tape R1230.word (explicit_masks _) R1230.groups
      R1230.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1230.weights by decide +kernel]
        exact R1230.endpoints_ok) (sorted_of_strict _ R1230.strict)

theorem row1231 : RowHistogram (V2K14MovingAffine09.part9[7]) := by
  let r := V2K14MovingAffine09.part9[7]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1231.groups R1231.strict
  · rw [show r.sourceIndex = 1262 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1231.tape R1231.word (explicit_masks _) R1231.groups
      R1231.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1231.weights by decide +kernel]
        exact R1231.endpoints_ok) (sorted_of_strict _ R1231.strict)

theorem V2K14GroupRows153_covered : ∀ r ∈ V2K14MovingAffine09.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1224
  · exact row1225
  · exact row1226
  · exact row1227
  · exact row1228
  · exact row1229
  · exact row1230
  · exact row1231

end DistinctCycleLengths.V2K14Moving.GroupChecks
