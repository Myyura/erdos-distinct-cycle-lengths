module
public import DistinctCycleLengths.V2K14MovingAffine10
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1328
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1329
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1330
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence1331
public import DistinctCycleLengths.V2K14GroupEvidence1332
public import DistinctCycleLengths.V2K14Shape21
public import DistinctCycleLengths.V2K14GroupEvidence1333
public import DistinctCycleLengths.V2K14GroupEvidence1334
public import DistinctCycleLengths.V2K14GroupEvidence1335
public import DistinctCycleLengths.V2K14Shape20

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1328 : RowHistogram (V2K14MovingAffine10.part6[0]) := by
  let r := V2K14MovingAffine10.part6[0]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1328.groups R1328.strict
  · rw [show r.sourceIndex = 1359 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1328.tape R1328.word (explicit_masks _) R1328.groups
      R1328.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1328.weights by decide +kernel]
        exact R1328.endpoints_ok) (sorted_of_strict _ R1328.strict)

theorem row1329 : RowHistogram (V2K14MovingAffine10.part6[1]) := by
  let r := V2K14MovingAffine10.part6[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1329.groups R1329.strict
  · rw [show r.sourceIndex = 1360 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1329.tape R1329.word (explicit_masks _) R1329.groups
      R1329.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1329.weights by decide +kernel]
        exact R1329.endpoints_ok) (sorted_of_strict _ R1329.strict)

theorem row1330 : RowHistogram (V2K14MovingAffine10.part6[2]) := by
  let r := V2K14MovingAffine10.part6[2]
  let s := Spectra.shape129
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1330.groups R1330.strict
  · rw [show r.sourceIndex = 1361 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1330.tape R1330.word (explicit_masks _) R1330.groups
      R1330.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1330.weights by decide +kernel]
        exact R1330.endpoints_ok) (sorted_of_strict _ R1330.strict)

theorem row1331 : RowHistogram (V2K14MovingAffine10.part6[3]) := by
  let r := V2K14MovingAffine10.part6[3]
  let s := Spectra.shape49
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1331.groups R1331.strict
  · rw [show r.sourceIndex = 1362 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1331.tape R1331.word (explicit_masks _) R1331.groups
      R1331.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1331.weights by decide +kernel]
        exact R1331.endpoints_ok) (sorted_of_strict _ R1331.strict)

theorem row1332 : RowHistogram (V2K14MovingAffine10.part6[4]) := by
  let r := V2K14MovingAffine10.part6[4]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1332.groups R1332.strict
  · rw [show r.sourceIndex = 1363 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1332.tape R1332.word (explicit_masks _) R1332.groups
      R1332.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1332.weights by decide +kernel]
        exact R1332.endpoints_ok) (sorted_of_strict _ R1332.strict)

theorem row1333 : RowHistogram (V2K14MovingAffine10.part6[5]) := by
  let r := V2K14MovingAffine10.part6[5]
  let s := Spectra.shape87
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1333.groups R1333.strict
  · rw [show r.sourceIndex = 1364 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1333.tape R1333.word (explicit_masks _) R1333.groups
      R1333.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1333.weights by decide +kernel]
        exact R1333.endpoints_ok) (sorted_of_strict _ R1333.strict)

theorem row1334 : RowHistogram (V2K14MovingAffine10.part6[6]) := by
  let r := V2K14MovingAffine10.part6[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1334.groups R1334.strict
  · rw [show r.sourceIndex = 1365 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1334.tape R1334.word (explicit_masks _) R1334.groups
      R1334.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1334.weights by decide +kernel]
        exact R1334.endpoints_ok) (sorted_of_strict _ R1334.strict)

theorem row1335 : RowHistogram (V2K14MovingAffine10.part6[7]) := by
  let r := V2K14MovingAffine10.part6[7]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1335.groups R1335.strict
  · rw [show r.sourceIndex = 1366 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1335.tape R1335.word (explicit_masks _) R1335.groups
      R1335.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1335.weights by decide +kernel]
        exact R1335.endpoints_ok) (sorted_of_strict _ R1335.strict)

theorem V2K14GroupRows166_covered : ∀ r ∈ V2K14MovingAffine10.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1328
  · exact row1329
  · exact row1330
  · exact row1331
  · exact row1332
  · exact row1333
  · exact row1334
  · exact row1335

end DistinctCycleLengths.V2K14Moving.GroupChecks
