module
public import DistinctCycleLengths.V2K14MovingAffine10
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1288
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence1289
public import DistinctCycleLengths.V2K14Shape30
public import DistinctCycleLengths.V2K14GroupEvidence1290
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence1291
public import DistinctCycleLengths.V2K14Shape15
public import DistinctCycleLengths.V2K14GroupEvidence1292
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1293
public import DistinctCycleLengths.V2K14GroupEvidence1294
public import DistinctCycleLengths.V2K14GroupEvidence1295
public import DistinctCycleLengths.V2K14Shape22

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1288 : RowHistogram (V2K14MovingAffine10.part1[0]) := by
  let r := V2K14MovingAffine10.part1[0]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1288.groups R1288.strict
  · rw [show r.sourceIndex = 1319 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1288.tape R1288.word (explicit_masks _) R1288.groups
      R1288.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1288.weights by decide +kernel]
        exact R1288.endpoints_ok) (sorted_of_strict _ R1288.strict)

theorem row1289 : RowHistogram (V2K14MovingAffine10.part1[1]) := by
  let r := V2K14MovingAffine10.part1[1]
  let s := Spectra.shape120
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1289.groups R1289.strict
  · rw [show r.sourceIndex = 1320 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1289.tape R1289.word (explicit_masks _) R1289.groups
      R1289.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1289.weights by decide +kernel]
        exact R1289.endpoints_ok) (sorted_of_strict _ R1289.strict)

theorem row1290 : RowHistogram (V2K14MovingAffine10.part1[2]) := by
  let r := V2K14MovingAffine10.part1[2]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1290.groups R1290.strict
  · rw [show r.sourceIndex = 1321 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R1290.tape R1290.word (explicit_masks _) R1290.groups
      R1290.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1290.weights by decide +kernel]
        exact R1290.endpoints_ok) (sorted_of_strict _ R1290.strict)

theorem row1291 : RowHistogram (V2K14MovingAffine10.part1[3]) := by
  let r := V2K14MovingAffine10.part1[3]
  let s := Spectra.shape60
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1291.groups R1291.strict
  · rw [show r.sourceIndex = 1322 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1291.tape R1291.word (explicit_masks _) R1291.groups
      R1291.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1291.weights by decide +kernel]
        exact R1291.endpoints_ok) (sorted_of_strict _ R1291.strict)

theorem row1292 : RowHistogram (V2K14MovingAffine10.part1[4]) := by
  let r := V2K14MovingAffine10.part1[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1292.groups R1292.strict
  · rw [show r.sourceIndex = 1323 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1292.tape R1292.word (explicit_masks _) R1292.groups
      R1292.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1292.weights by decide +kernel]
        exact R1292.endpoints_ok) (sorted_of_strict _ R1292.strict)

theorem row1293 : RowHistogram (V2K14MovingAffine10.part1[5]) := by
  let r := V2K14MovingAffine10.part1[5]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1293.groups R1293.strict
  · rw [show r.sourceIndex = 1324 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1293.tape R1293.word (explicit_masks _) R1293.groups
      R1293.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1293.weights by decide +kernel]
        exact R1293.endpoints_ok) (sorted_of_strict _ R1293.strict)

theorem row1294 : RowHistogram (V2K14MovingAffine10.part1[6]) := by
  let r := V2K14MovingAffine10.part1[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1294.groups R1294.strict
  · rw [show r.sourceIndex = 1325 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1294.tape R1294.word (explicit_masks _) R1294.groups
      R1294.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1294.weights by decide +kernel]
        exact R1294.endpoints_ok) (sorted_of_strict _ R1294.strict)

theorem row1295 : RowHistogram (V2K14MovingAffine10.part1[7]) := by
  let r := V2K14MovingAffine10.part1[7]
  let s := Spectra.shape91
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1295.groups R1295.strict
  · rw [show r.sourceIndex = 1326 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1295.tape R1295.word (explicit_masks _) R1295.groups
      R1295.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1295.weights by decide +kernel]
        exact R1295.endpoints_ok) (sorted_of_strict _ R1295.strict)

theorem V2K14GroupRows161_covered : ∀ r ∈ V2K14MovingAffine10.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1288
  · exact row1289
  · exact row1290
  · exact row1291
  · exact row1292
  · exact row1293
  · exact row1294
  · exact row1295

end DistinctCycleLengths.V2K14Moving.GroupChecks
