module
public import DistinctCycleLengths.V2K14MovingAffine11
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1440
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1441
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1442
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1443
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence1444
public import DistinctCycleLengths.V2K14GroupEvidence1445
public import DistinctCycleLengths.V2K14Shape35
public import DistinctCycleLengths.V2K14GroupEvidence1446
public import DistinctCycleLengths.V2K14Shape06
public import DistinctCycleLengths.V2K14GroupEvidence1447
public import DistinctCycleLengths.V2K14Shape29

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1440 : RowHistogram (V2K14MovingAffine11.part4[0]) := by
  let r := V2K14MovingAffine11.part4[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1440.groups R1440.strict
  · rw [show r.sourceIndex = 1472 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1440.tape R1440.word (explicit_masks _) R1440.groups
      R1440.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1440.weights by decide +kernel]
        exact R1440.endpoints_ok) (sorted_of_strict _ R1440.strict)

theorem row1441 : RowHistogram (V2K14MovingAffine11.part4[1]) := by
  let r := V2K14MovingAffine11.part4[1]
  let s := Spectra.shape18
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1441.groups R1441.strict
  · rw [show r.sourceIndex = 1473 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R1441.tape R1441.word (explicit_masks _) R1441.groups
      R1441.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1441.weights by decide +kernel]
        exact R1441.endpoints_ok) (sorted_of_strict _ R1441.strict)

theorem row1442 : RowHistogram (V2K14MovingAffine11.part4[2]) := by
  let r := V2K14MovingAffine11.part4[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1442.groups R1442.strict
  · rw [show r.sourceIndex = 1474 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1442.tape R1442.word (explicit_masks _) R1442.groups
      R1442.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1442.weights by decide +kernel]
        exact R1442.endpoints_ok) (sorted_of_strict _ R1442.strict)

theorem row1443 : RowHistogram (V2K14MovingAffine11.part4[3]) := by
  let r := V2K14MovingAffine11.part4[3]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1443.groups R1443.strict
  · rw [show r.sourceIndex = 1475 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1443.tape R1443.word (explicit_masks _) R1443.groups
      R1443.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1443.weights by decide +kernel]
        exact R1443.endpoints_ok) (sorted_of_strict _ R1443.strict)

theorem row1444 : RowHistogram (V2K14MovingAffine11.part4[4]) := by
  let r := V2K14MovingAffine11.part4[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1444.groups R1444.strict
  · rw [show r.sourceIndex = 1476 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1444.tape R1444.word (explicit_masks _) R1444.groups
      R1444.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1444.weights by decide +kernel]
        exact R1444.endpoints_ok) (sorted_of_strict _ R1444.strict)

theorem row1445 : RowHistogram (V2K14MovingAffine11.part4[5]) := by
  let r := V2K14MovingAffine11.part4[5]
  let s := Spectra.shape143
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1445.groups R1445.strict
  · rw [show r.sourceIndex = 1477 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1445.tape R1445.word (explicit_masks _) R1445.groups
      R1445.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1445.weights by decide +kernel]
        exact R1445.endpoints_ok) (sorted_of_strict _ R1445.strict)

theorem row1446 : RowHistogram (V2K14MovingAffine11.part4[6]) := by
  let r := V2K14MovingAffine11.part4[6]
  let s := Spectra.shape25
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1446.groups R1446.strict
  · rw [show r.sourceIndex = 1478 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1446.tape R1446.word (explicit_masks _) R1446.groups
      R1446.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1446.weights by decide +kernel]
        exact R1446.endpoints_ok) (sorted_of_strict _ R1446.strict)

theorem row1447 : RowHistogram (V2K14MovingAffine11.part4[7]) := by
  let r := V2K14MovingAffine11.part4[7]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1447.groups R1447.strict
  · rw [show r.sourceIndex = 1479 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1447.tape R1447.word (explicit_masks _) R1447.groups
      R1447.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1447.weights by decide +kernel]
        exact R1447.endpoints_ok) (sorted_of_strict _ R1447.strict)

theorem V2K14GroupRows180_covered : ∀ r ∈ V2K14MovingAffine11.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1440
  · exact row1441
  · exact row1442
  · exact row1443
  · exact row1444
  · exact row1445
  · exact row1446
  · exact row1447

end DistinctCycleLengths.V2K14Moving.GroupChecks
