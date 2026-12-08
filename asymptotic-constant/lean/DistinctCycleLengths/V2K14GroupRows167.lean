module
public import DistinctCycleLengths.V2K14MovingAffine10
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1336
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence1337
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1338
public import DistinctCycleLengths.V2K14Shape21
public import DistinctCycleLengths.V2K14GroupEvidence1339
public import DistinctCycleLengths.V2K14Shape22
public import DistinctCycleLengths.V2K14GroupEvidence1340
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1341
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence1342
public import DistinctCycleLengths.V2K14Shape10
public import DistinctCycleLengths.V2K14GroupEvidence1343
public import DistinctCycleLengths.V2K14Shape17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1336 : RowHistogram (V2K14MovingAffine10.part7[0]) := by
  let r := V2K14MovingAffine10.part7[0]
  let s := Spectra.shape125
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1336.groups R1336.strict
  · rw [show r.sourceIndex = 1367 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1336.tape R1336.word (explicit_masks _) R1336.groups
      R1336.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1336.weights by decide +kernel]
        exact R1336.endpoints_ok) (sorted_of_strict _ R1336.strict)

theorem row1337 : RowHistogram (V2K14MovingAffine10.part7[1]) := by
  let r := V2K14MovingAffine10.part7[1]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1337.groups R1337.strict
  · rw [show r.sourceIndex = 1368 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1337.tape R1337.word (explicit_masks _) R1337.groups
      R1337.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1337.weights by decide +kernel]
        exact R1337.endpoints_ok) (sorted_of_strict _ R1337.strict)

theorem row1338 : RowHistogram (V2K14MovingAffine10.part7[2]) := by
  let r := V2K14MovingAffine10.part7[2]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1338.groups R1338.strict
  · rw [show r.sourceIndex = 1369 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1338.tape R1338.word (explicit_masks _) R1338.groups
      R1338.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1338.weights by decide +kernel]
        exact R1338.endpoints_ok) (sorted_of_strict _ R1338.strict)

theorem row1339 : RowHistogram (V2K14MovingAffine10.part7[3]) := by
  let r := V2K14MovingAffine10.part7[3]
  let s := Spectra.shape89
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1339.groups R1339.strict
  · rw [show r.sourceIndex = 1370 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1339.tape R1339.word (explicit_masks _) R1339.groups
      R1339.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1339.weights by decide +kernel]
        exact R1339.endpoints_ok) (sorted_of_strict _ R1339.strict)

theorem row1340 : RowHistogram (V2K14MovingAffine10.part7[4]) := by
  let r := V2K14MovingAffine10.part7[4]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1340.groups R1340.strict
  · rw [show r.sourceIndex = 1371 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1340.tape R1340.word (explicit_masks _) R1340.groups
      R1340.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1340.weights by decide +kernel]
        exact R1340.endpoints_ok) (sorted_of_strict _ R1340.strict)

theorem row1341 : RowHistogram (V2K14MovingAffine10.part7[5]) := by
  let r := V2K14MovingAffine10.part7[5]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1341.groups R1341.strict
  · rw [show r.sourceIndex = 1372 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1341.tape R1341.word (explicit_masks _) R1341.groups
      R1341.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1341.weights by decide +kernel]
        exact R1341.endpoints_ok) (sorted_of_strict _ R1341.strict)

theorem row1342 : RowHistogram (V2K14MovingAffine10.part7[6]) := by
  let r := V2K14MovingAffine10.part7[6]
  let s := Spectra.shape40
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1342.groups R1342.strict
  · rw [show r.sourceIndex = 1373 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1342.tape R1342.word (explicit_masks _) R1342.groups
      R1342.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1342.weights by decide +kernel]
        exact R1342.endpoints_ok) (sorted_of_strict _ R1342.strict)

theorem row1343 : RowHistogram (V2K14MovingAffine10.part7[7]) := by
  let r := V2K14MovingAffine10.part7[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1343.groups R1343.strict
  · rw [show r.sourceIndex = 1374 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1343.tape R1343.word (explicit_masks _) R1343.groups
      R1343.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1343.weights by decide +kernel]
        exact R1343.endpoints_ok) (sorted_of_strict _ R1343.strict)

theorem V2K14GroupRows167_covered : ∀ r ∈ V2K14MovingAffine10.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1336
  · exact row1337
  · exact row1338
  · exact row1339
  · exact row1340
  · exact row1341
  · exact row1342
  · exact row1343

end DistinctCycleLengths.V2K14Moving.GroupChecks
