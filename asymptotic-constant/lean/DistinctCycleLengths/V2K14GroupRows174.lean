module
public import DistinctCycleLengths.V2K14MovingAffine10
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1392
public import DistinctCycleLengths.V2K14Shape34
public import DistinctCycleLengths.V2K14GroupEvidence1393
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1394
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence1395
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence1396
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1397
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1398
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence1399
public import DistinctCycleLengths.V2K14Shape30

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1392 : RowHistogram (V2K14MovingAffine10.part14[0]) := by
  let r := V2K14MovingAffine10.part14[0]
  let s := Spectra.shape136
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1392.groups R1392.strict
  · rw [show r.sourceIndex = 1423 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1392.tape R1392.word (explicit_masks _) R1392.groups
      R1392.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1392.weights by decide +kernel]
        exact R1392.endpoints_ok) (sorted_of_strict _ R1392.strict)

theorem row1393 : RowHistogram (V2K14MovingAffine10.part14[1]) := by
  let r := V2K14MovingAffine10.part14[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1393.groups R1393.strict
  · rw [show r.sourceIndex = 1424 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1393.tape R1393.word (explicit_masks _) R1393.groups
      R1393.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1393.weights by decide +kernel]
        exact R1393.endpoints_ok) (sorted_of_strict _ R1393.strict)

theorem row1394 : RowHistogram (V2K14MovingAffine10.part14[2]) := by
  let r := V2K14MovingAffine10.part14[2]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1394.groups R1394.strict
  · rw [show r.sourceIndex = 1425 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1394.tape R1394.word (explicit_masks _) R1394.groups
      R1394.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1394.weights by decide +kernel]
        exact R1394.endpoints_ok) (sorted_of_strict _ R1394.strict)

theorem row1395 : RowHistogram (V2K14MovingAffine10.part14[3]) := by
  let r := V2K14MovingAffine10.part14[3]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1395.groups R1395.strict
  · rw [show r.sourceIndex = 1426 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1395.tape R1395.word (explicit_masks _) R1395.groups
      R1395.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1395.weights by decide +kernel]
        exact R1395.endpoints_ok) (sorted_of_strict _ R1395.strict)

theorem row1396 : RowHistogram (V2K14MovingAffine10.part14[4]) := by
  let r := V2K14MovingAffine10.part14[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1396.groups R1396.strict
  · rw [show r.sourceIndex = 1427 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1396.tape R1396.word (explicit_masks _) R1396.groups
      R1396.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1396.weights by decide +kernel]
        exact R1396.endpoints_ok) (sorted_of_strict _ R1396.strict)

theorem row1397 : RowHistogram (V2K14MovingAffine10.part14[5]) := by
  let r := V2K14MovingAffine10.part14[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1397.groups R1397.strict
  · rw [show r.sourceIndex = 1428 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1397.tape R1397.word (explicit_masks _) R1397.groups
      R1397.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1397.weights by decide +kernel]
        exact R1397.endpoints_ok) (sorted_of_strict _ R1397.strict)

theorem row1398 : RowHistogram (V2K14MovingAffine10.part14[6]) := by
  let r := V2K14MovingAffine10.part14[6]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1398.groups R1398.strict
  · rw [show r.sourceIndex = 1429 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1398.tape R1398.word (explicit_masks _) R1398.groups
      R1398.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1398.weights by decide +kernel]
        exact R1398.endpoints_ok) (sorted_of_strict _ R1398.strict)

theorem row1399 : RowHistogram (V2K14MovingAffine10.part14[7]) := by
  let r := V2K14MovingAffine10.part14[7]
  let s := Spectra.shape123
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1399.groups R1399.strict
  · rw [show r.sourceIndex = 1430 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1399.tape R1399.word (explicit_masks _) R1399.groups
      R1399.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1399.weights by decide +kernel]
        exact R1399.endpoints_ok) (sorted_of_strict _ R1399.strict)

theorem V2K14GroupRows174_covered : ∀ r ∈ V2K14MovingAffine10.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1392
  · exact row1393
  · exact row1394
  · exact row1395
  · exact row1396
  · exact row1397
  · exact row1398
  · exact row1399

end DistinctCycleLengths.V2K14Moving.GroupChecks
