module
public import DistinctCycleLengths.V2K14MovingAffine10
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1304
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence1305
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence1306
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1307
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence1308
public import DistinctCycleLengths.V2K14Shape19
public import DistinctCycleLengths.V2K14GroupEvidence1309
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1310
public import DistinctCycleLengths.V2K14Shape15
public import DistinctCycleLengths.V2K14GroupEvidence1311
public import DistinctCycleLengths.V2K14Shape00

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1304 : RowHistogram (V2K14MovingAffine10.part3[0]) := by
  let r := V2K14MovingAffine10.part3[0]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1304.groups R1304.strict
  · rw [show r.sourceIndex = 1335 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1304.tape R1304.word (explicit_masks _) R1304.groups
      R1304.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1304.weights by decide +kernel]
        exact R1304.endpoints_ok) (sorted_of_strict _ R1304.strict)

theorem row1305 : RowHistogram (V2K14MovingAffine10.part3[1]) := by
  let r := V2K14MovingAffine10.part3[1]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1305.groups R1305.strict
  · rw [show r.sourceIndex = 1336 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1305.tape R1305.word (explicit_masks _) R1305.groups
      R1305.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1305.weights by decide +kernel]
        exact R1305.endpoints_ok) (sorted_of_strict _ R1305.strict)

theorem row1306 : RowHistogram (V2K14MovingAffine10.part3[2]) := by
  let r := V2K14MovingAffine10.part3[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1306.groups R1306.strict
  · rw [show r.sourceIndex = 1337 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1306.tape R1306.word (explicit_masks _) R1306.groups
      R1306.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1306.weights by decide +kernel]
        exact R1306.endpoints_ok) (sorted_of_strict _ R1306.strict)

theorem row1307 : RowHistogram (V2K14MovingAffine10.part3[3]) := by
  let r := V2K14MovingAffine10.part3[3]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1307.groups R1307.strict
  · rw [show r.sourceIndex = 1338 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1307.tape R1307.word (explicit_masks _) R1307.groups
      R1307.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1307.weights by decide +kernel]
        exact R1307.endpoints_ok) (sorted_of_strict _ R1307.strict)

theorem row1308 : RowHistogram (V2K14MovingAffine10.part3[4]) := by
  let r := V2K14MovingAffine10.part3[4]
  let s := Spectra.shape76
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1308.groups R1308.strict
  · rw [show r.sourceIndex = 1339 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1308.tape R1308.word (explicit_masks _) R1308.groups
      R1308.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1308.weights by decide +kernel]
        exact R1308.endpoints_ok) (sorted_of_strict _ R1308.strict)

theorem row1309 : RowHistogram (V2K14MovingAffine10.part3[5]) := by
  let r := V2K14MovingAffine10.part3[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1309.groups R1309.strict
  · rw [show r.sourceIndex = 1340 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1309.tape R1309.word (explicit_masks _) R1309.groups
      R1309.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1309.weights by decide +kernel]
        exact R1309.endpoints_ok) (sorted_of_strict _ R1309.strict)

theorem row1310 : RowHistogram (V2K14MovingAffine10.part3[6]) := by
  let r := V2K14MovingAffine10.part3[6]
  let s := Spectra.shape62
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1310.groups R1310.strict
  · rw [show r.sourceIndex = 1341 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1310.tape R1310.word (explicit_masks _) R1310.groups
      R1310.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1310.weights by decide +kernel]
        exact R1310.endpoints_ok) (sorted_of_strict _ R1310.strict)

theorem row1311 : RowHistogram (V2K14MovingAffine10.part3[7]) := by
  let r := V2K14MovingAffine10.part3[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1311.groups R1311.strict
  · rw [show r.sourceIndex = 1342 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1311.tape R1311.word (explicit_masks _) R1311.groups
      R1311.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1311.weights by decide +kernel]
        exact R1311.endpoints_ok) (sorted_of_strict _ R1311.strict)

theorem V2K14GroupRows163_covered : ∀ r ∈ V2K14MovingAffine10.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1304
  · exact row1305
  · exact row1306
  · exact row1307
  · exact row1308
  · exact row1309
  · exact row1310
  · exact row1311

end DistinctCycleLengths.V2K14Moving.GroupChecks
