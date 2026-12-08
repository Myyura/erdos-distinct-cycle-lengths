module
public import DistinctCycleLengths.V2K14MovingAffine12
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1576
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence1577
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence1578
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1579
public import DistinctCycleLengths.V2K14GroupEvidence1580
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1581
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1582
public import DistinctCycleLengths.V2K14Shape05
public import DistinctCycleLengths.V2K14GroupEvidence1583
public import DistinctCycleLengths.V2K14Shape13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1576 : RowHistogram (V2K14MovingAffine12.part5[0]) := by
  let r := V2K14MovingAffine12.part5[0]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1576.groups R1576.strict
  · rw [show r.sourceIndex = 1620 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1576.tape R1576.word (explicit_masks _) R1576.groups
      R1576.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1576.weights by decide +kernel]
        exact R1576.endpoints_ok) (sorted_of_strict _ R1576.strict)

theorem row1577 : RowHistogram (V2K14MovingAffine12.part5[1]) := by
  let r := V2K14MovingAffine12.part5[1]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1577.groups R1577.strict
  · rw [show r.sourceIndex = 1621 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1577.tape R1577.word (explicit_masks _) R1577.groups
      R1577.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1577.weights by decide +kernel]
        exact R1577.endpoints_ok) (sorted_of_strict _ R1577.strict)

theorem row1578 : RowHistogram (V2K14MovingAffine12.part5[2]) := by
  let r := V2K14MovingAffine12.part5[2]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1578.groups R1578.strict
  · rw [show r.sourceIndex = 1622 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1578.tape R1578.word (explicit_masks _) R1578.groups
      R1578.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1578.weights by decide +kernel]
        exact R1578.endpoints_ok) (sorted_of_strict _ R1578.strict)

theorem row1579 : RowHistogram (V2K14MovingAffine12.part5[3]) := by
  let r := V2K14MovingAffine12.part5[3]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1579.groups R1579.strict
  · rw [show r.sourceIndex = 1623 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1579.tape R1579.word (explicit_masks _) R1579.groups
      R1579.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1579.weights by decide +kernel]
        exact R1579.endpoints_ok) (sorted_of_strict _ R1579.strict)

theorem row1580 : RowHistogram (V2K14MovingAffine12.part5[4]) := by
  let r := V2K14MovingAffine12.part5[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1580.groups R1580.strict
  · rw [show r.sourceIndex = 1624 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1580.tape R1580.word (explicit_masks _) R1580.groups
      R1580.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1580.weights by decide +kernel]
        exact R1580.endpoints_ok) (sorted_of_strict _ R1580.strict)

theorem row1581 : RowHistogram (V2K14MovingAffine12.part5[5]) := by
  let r := V2K14MovingAffine12.part5[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1581.groups R1581.strict
  · rw [show r.sourceIndex = 1625 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1581.tape R1581.word (explicit_masks _) R1581.groups
      R1581.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1581.weights by decide +kernel]
        exact R1581.endpoints_ok) (sorted_of_strict _ R1581.strict)

theorem row1582 : RowHistogram (V2K14MovingAffine12.part5[6]) := by
  let r := V2K14MovingAffine12.part5[6]
  let s := Spectra.shape20
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1582.groups R1582.strict
  · rw [show r.sourceIndex = 1626 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R1582.tape R1582.word (explicit_masks _) R1582.groups
      R1582.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1582.weights by decide +kernel]
        exact R1582.endpoints_ok) (sorted_of_strict _ R1582.strict)

theorem row1583 : RowHistogram (V2K14MovingAffine12.part5[7]) := by
  let r := V2K14MovingAffine12.part5[7]
  let s := Spectra.shape55
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1583.groups R1583.strict
  · rw [show r.sourceIndex = 1627 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1583.tape R1583.word (explicit_masks _) R1583.groups
      R1583.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1583.weights by decide +kernel]
        exact R1583.endpoints_ok) (sorted_of_strict _ R1583.strict)

theorem V2K14GroupRows197_covered : ∀ r ∈ V2K14MovingAffine12.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1576
  · exact row1577
  · exact row1578
  · exact row1579
  · exact row1580
  · exact row1581
  · exact row1582
  · exact row1583

end DistinctCycleLengths.V2K14Moving.GroupChecks
