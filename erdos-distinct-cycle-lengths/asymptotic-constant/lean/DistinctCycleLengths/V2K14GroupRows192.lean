module
public import DistinctCycleLengths.V2K14MovingAffine12
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1536
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence1537
public import DistinctCycleLengths.V2K14GroupEvidence1538
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence1539
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1540
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence1541
public import DistinctCycleLengths.V2K14GroupEvidence1542
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1543

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1536 : RowHistogram (V2K14MovingAffine12.part0[0]) := by
  let r := V2K14MovingAffine12.part0[0]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1536.groups R1536.strict
  · rw [show r.sourceIndex = 1568 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1536.tape R1536.word (explicit_masks _) R1536.groups
      R1536.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1536.weights by decide +kernel]
        exact R1536.endpoints_ok) (sorted_of_strict _ R1536.strict)

theorem row1537 : RowHistogram (V2K14MovingAffine12.part0[1]) := by
  let r := V2K14MovingAffine12.part0[1]
  let s := Spectra.shape4
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1537.groups R1537.strict
  · rw [show r.sourceIndex = 1569 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1537.tape R1537.word (explicit_masks _) R1537.groups
      R1537.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1537.weights by decide +kernel]
        exact R1537.endpoints_ok) (sorted_of_strict _ R1537.strict)

theorem row1538 : RowHistogram (V2K14MovingAffine12.part0[2]) := by
  let r := V2K14MovingAffine12.part0[2]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1538.groups R1538.strict
  · rw [show r.sourceIndex = 1570 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1538.tape R1538.word (explicit_masks _) R1538.groups
      R1538.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1538.weights by decide +kernel]
        exact R1538.endpoints_ok) (sorted_of_strict _ R1538.strict)

theorem row1539 : RowHistogram (V2K14MovingAffine12.part0[3]) := by
  let r := V2K14MovingAffine12.part0[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1539.groups R1539.strict
  · rw [show r.sourceIndex = 1571 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1539.tape R1539.word (explicit_masks _) R1539.groups
      R1539.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1539.weights by decide +kernel]
        exact R1539.endpoints_ok) (sorted_of_strict _ R1539.strict)

theorem row1540 : RowHistogram (V2K14MovingAffine12.part0[4]) := by
  let r := V2K14MovingAffine12.part0[4]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1540.groups R1540.strict
  · rw [show r.sourceIndex = 1572 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1540.tape R1540.word (explicit_masks _) R1540.groups
      R1540.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1540.weights by decide +kernel]
        exact R1540.endpoints_ok) (sorted_of_strict _ R1540.strict)

theorem row1541 : RowHistogram (V2K14MovingAffine12.part0[5]) := by
  let r := V2K14MovingAffine12.part0[5]
  let s := Spectra.shape4
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1541.groups R1541.strict
  · rw [show r.sourceIndex = 1585 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1541.tape R1541.word (explicit_masks _) R1541.groups
      R1541.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1541.weights by decide +kernel]
        exact R1541.endpoints_ok) (sorted_of_strict _ R1541.strict)

theorem row1542 : RowHistogram (V2K14MovingAffine12.part0[6]) := by
  let r := V2K14MovingAffine12.part0[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1542.groups R1542.strict
  · rw [show r.sourceIndex = 1586 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1542.tape R1542.word (explicit_masks _) R1542.groups
      R1542.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1542.weights by decide +kernel]
        exact R1542.endpoints_ok) (sorted_of_strict _ R1542.strict)

theorem row1543 : RowHistogram (V2K14MovingAffine12.part0[7]) := by
  let r := V2K14MovingAffine12.part0[7]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1543.groups R1543.strict
  · rw [show r.sourceIndex = 1587 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1543.tape R1543.word (explicit_masks _) R1543.groups
      R1543.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1543.weights by decide +kernel]
        exact R1543.endpoints_ok) (sorted_of_strict _ R1543.strict)

theorem V2K14GroupRows192_covered : ∀ r ∈ V2K14MovingAffine12.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1536
  · exact row1537
  · exact row1538
  · exact row1539
  · exact row1540
  · exact row1541
  · exact row1542
  · exact row1543

end DistinctCycleLengths.V2K14Moving.GroupChecks
