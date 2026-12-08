module
public import DistinctCycleLengths.V2K14MovingAffine11
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1504
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1505
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence1506
public import DistinctCycleLengths.V2K14GroupEvidence1507
public import DistinctCycleLengths.V2K14GroupEvidence1508
public import DistinctCycleLengths.V2K14GroupEvidence1509
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence1510
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1511

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1504 : RowHistogram (V2K14MovingAffine11.part12[0]) := by
  let r := V2K14MovingAffine11.part12[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1504.groups R1504.strict
  · rw [show r.sourceIndex = 1536 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1504.tape R1504.word (explicit_masks _) R1504.groups
      R1504.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1504.weights by decide +kernel]
        exact R1504.endpoints_ok) (sorted_of_strict _ R1504.strict)

theorem row1505 : RowHistogram (V2K14MovingAffine11.part12[1]) := by
  let r := V2K14MovingAffine11.part12[1]
  let s := Spectra.shape4
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1505.groups R1505.strict
  · rw [show r.sourceIndex = 1537 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1505.tape R1505.word (explicit_masks _) R1505.groups
      R1505.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1505.weights by decide +kernel]
        exact R1505.endpoints_ok) (sorted_of_strict _ R1505.strict)

theorem row1506 : RowHistogram (V2K14MovingAffine11.part12[2]) := by
  let r := V2K14MovingAffine11.part12[2]
  let s := Spectra.shape4
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1506.groups R1506.strict
  · rw [show r.sourceIndex = 1538 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1506.tape R1506.word (explicit_masks _) R1506.groups
      R1506.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1506.weights by decide +kernel]
        exact R1506.endpoints_ok) (sorted_of_strict _ R1506.strict)

theorem row1507 : RowHistogram (V2K14MovingAffine11.part12[3]) := by
  let r := V2K14MovingAffine11.part12[3]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1507.groups R1507.strict
  · rw [show r.sourceIndex = 1539 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1507.tape R1507.word (explicit_masks _) R1507.groups
      R1507.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1507.weights by decide +kernel]
        exact R1507.endpoints_ok) (sorted_of_strict _ R1507.strict)

theorem row1508 : RowHistogram (V2K14MovingAffine11.part12[4]) := by
  let r := V2K14MovingAffine11.part12[4]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1508.groups R1508.strict
  · rw [show r.sourceIndex = 1540 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1508.tape R1508.word (explicit_masks _) R1508.groups
      R1508.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1508.weights by decide +kernel]
        exact R1508.endpoints_ok) (sorted_of_strict _ R1508.strict)

theorem row1509 : RowHistogram (V2K14MovingAffine11.part12[5]) := by
  let r := V2K14MovingAffine11.part12[5]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1509.groups R1509.strict
  · rw [show r.sourceIndex = 1541 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1509.tape R1509.word (explicit_masks _) R1509.groups
      R1509.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1509.weights by decide +kernel]
        exact R1509.endpoints_ok) (sorted_of_strict _ R1509.strict)

theorem row1510 : RowHistogram (V2K14MovingAffine11.part12[6]) := by
  let r := V2K14MovingAffine11.part12[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1510.groups R1510.strict
  · rw [show r.sourceIndex = 1542 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1510.tape R1510.word (explicit_masks _) R1510.groups
      R1510.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1510.weights by decide +kernel]
        exact R1510.endpoints_ok) (sorted_of_strict _ R1510.strict)

theorem row1511 : RowHistogram (V2K14MovingAffine11.part12[7]) := by
  let r := V2K14MovingAffine11.part12[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1511.groups R1511.strict
  · rw [show r.sourceIndex = 1543 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1511.tape R1511.word (explicit_masks _) R1511.groups
      R1511.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1511.weights by decide +kernel]
        exact R1511.endpoints_ok) (sorted_of_strict _ R1511.strict)

theorem V2K14GroupRows188_covered : ∀ r ∈ V2K14MovingAffine11.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1504
  · exact row1505
  · exact row1506
  · exact row1507
  · exact row1508
  · exact row1509
  · exact row1510
  · exact row1511

end DistinctCycleLengths.V2K14Moving.GroupChecks
