module
public import DistinctCycleLengths.V2K14MovingAffine09
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1264
public import DistinctCycleLengths.V2K14Shape35
public import DistinctCycleLengths.V2K14GroupEvidence1265
public import DistinctCycleLengths.V2K14Shape36
public import DistinctCycleLengths.V2K14GroupEvidence1266
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence1267
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence1268
public import DistinctCycleLengths.V2K14GroupEvidence1269
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence1270
public import DistinctCycleLengths.V2K14GroupEvidence1271

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1264 : RowHistogram (V2K14MovingAffine09.part14[0]) := by
  let r := V2K14MovingAffine09.part14[0]
  let s := Spectra.shape143
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1264.groups R1264.strict
  · rw [show r.sourceIndex = 1295 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1264.tape R1264.word (explicit_masks _) R1264.groups
      R1264.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1264.weights by decide +kernel]
        exact R1264.endpoints_ok) (sorted_of_strict _ R1264.strict)

theorem row1265 : RowHistogram (V2K14MovingAffine09.part14[1]) := by
  let r := V2K14MovingAffine09.part14[1]
  let s := Spectra.shape147
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1265.groups R1265.strict
  · rw [show r.sourceIndex = 1296 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1265.tape R1265.word (explicit_masks _) R1265.groups
      R1265.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1265.weights by decide +kernel]
        exact R1265.endpoints_ok) (sorted_of_strict _ R1265.strict)

theorem row1266 : RowHistogram (V2K14MovingAffine09.part14[2]) := by
  let r := V2K14MovingAffine09.part14[2]
  let s := Spectra.shape130
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1266.groups R1266.strict
  · rw [show r.sourceIndex = 1297 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1266.tape R1266.word (explicit_masks _) R1266.groups
      R1266.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1266.weights by decide +kernel]
        exact R1266.endpoints_ok) (sorted_of_strict _ R1266.strict)

theorem row1267 : RowHistogram (V2K14MovingAffine09.part14[3]) := by
  let r := V2K14MovingAffine09.part14[3]
  let s := Spectra.shape125
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1267.groups R1267.strict
  · rw [show r.sourceIndex = 1298 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1267.tape R1267.word (explicit_masks _) R1267.groups
      R1267.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1267.weights by decide +kernel]
        exact R1267.endpoints_ok) (sorted_of_strict _ R1267.strict)

theorem row1268 : RowHistogram (V2K14MovingAffine09.part14[4]) := by
  let r := V2K14MovingAffine09.part14[4]
  let s := Spectra.shape140
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1268.groups R1268.strict
  · rw [show r.sourceIndex = 1299 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1268.tape R1268.word (explicit_masks _) R1268.groups
      R1268.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1268.weights by decide +kernel]
        exact R1268.endpoints_ok) (sorted_of_strict _ R1268.strict)

theorem row1269 : RowHistogram (V2K14MovingAffine09.part14[5]) := by
  let r := V2K14MovingAffine09.part14[5]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1269.groups R1269.strict
  · rw [show r.sourceIndex = 1300 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1269.tape R1269.word (explicit_masks _) R1269.groups
      R1269.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1269.weights by decide +kernel]
        exact R1269.endpoints_ok) (sorted_of_strict _ R1269.strict)

theorem row1270 : RowHistogram (V2K14MovingAffine09.part14[6]) := by
  let r := V2K14MovingAffine09.part14[6]
  let s := Spectra.shape141
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1270.groups R1270.strict
  · rw [show r.sourceIndex = 1301 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1270.tape R1270.word (explicit_masks _) R1270.groups
      R1270.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1270.weights by decide +kernel]
        exact R1270.endpoints_ok) (sorted_of_strict _ R1270.strict)

theorem row1271 : RowHistogram (V2K14MovingAffine09.part14[7]) := by
  let r := V2K14MovingAffine09.part14[7]
  let s := Spectra.shape125
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1271.groups R1271.strict
  · rw [show r.sourceIndex = 1302 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1271.tape R1271.word (explicit_masks _) R1271.groups
      R1271.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1271.weights by decide +kernel]
        exact R1271.endpoints_ok) (sorted_of_strict _ R1271.strict)

theorem V2K14GroupRows158_covered : ∀ r ∈ V2K14MovingAffine09.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1264
  · exact row1265
  · exact row1266
  · exact row1267
  · exact row1268
  · exact row1269
  · exact row1270
  · exact row1271

end DistinctCycleLengths.V2K14Moving.GroupChecks
