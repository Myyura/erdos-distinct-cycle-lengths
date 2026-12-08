module
public import DistinctCycleLengths.V2K14MovingAffine11
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1496
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1497
public import DistinctCycleLengths.V2K14GroupEvidence1498
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence1499
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1500
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1501
public import DistinctCycleLengths.V2K14GroupEvidence1502
public import DistinctCycleLengths.V2K14GroupEvidence1503

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1496 : RowHistogram (V2K14MovingAffine11.part11[0]) := by
  let r := V2K14MovingAffine11.part11[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1496.groups R1496.strict
  · rw [show r.sourceIndex = 1528 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1496.tape R1496.word (explicit_masks _) R1496.groups
      R1496.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1496.weights by decide +kernel]
        exact R1496.endpoints_ok) (sorted_of_strict _ R1496.strict)

theorem row1497 : RowHistogram (V2K14MovingAffine11.part11[1]) := by
  let r := V2K14MovingAffine11.part11[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1497.groups R1497.strict
  · rw [show r.sourceIndex = 1529 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1497.tape R1497.word (explicit_masks _) R1497.groups
      R1497.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1497.weights by decide +kernel]
        exact R1497.endpoints_ok) (sorted_of_strict _ R1497.strict)

theorem row1498 : RowHistogram (V2K14MovingAffine11.part11[2]) := by
  let r := V2K14MovingAffine11.part11[2]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1498.groups R1498.strict
  · rw [show r.sourceIndex = 1530 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1498.tape R1498.word (explicit_masks _) R1498.groups
      R1498.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1498.weights by decide +kernel]
        exact R1498.endpoints_ok) (sorted_of_strict _ R1498.strict)

theorem row1499 : RowHistogram (V2K14MovingAffine11.part11[3]) := by
  let r := V2K14MovingAffine11.part11[3]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1499.groups R1499.strict
  · rw [show r.sourceIndex = 1531 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1499.tape R1499.word (explicit_masks _) R1499.groups
      R1499.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1499.weights by decide +kernel]
        exact R1499.endpoints_ok) (sorted_of_strict _ R1499.strict)

theorem row1500 : RowHistogram (V2K14MovingAffine11.part11[4]) := by
  let r := V2K14MovingAffine11.part11[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1500.groups R1500.strict
  · rw [show r.sourceIndex = 1532 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1500.tape R1500.word (explicit_masks _) R1500.groups
      R1500.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1500.weights by decide +kernel]
        exact R1500.endpoints_ok) (sorted_of_strict _ R1500.strict)

theorem row1501 : RowHistogram (V2K14MovingAffine11.part11[5]) := by
  let r := V2K14MovingAffine11.part11[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1501.groups R1501.strict
  · rw [show r.sourceIndex = 1533 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1501.tape R1501.word (explicit_masks _) R1501.groups
      R1501.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1501.weights by decide +kernel]
        exact R1501.endpoints_ok) (sorted_of_strict _ R1501.strict)

theorem row1502 : RowHistogram (V2K14MovingAffine11.part11[6]) := by
  let r := V2K14MovingAffine11.part11[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1502.groups R1502.strict
  · rw [show r.sourceIndex = 1534 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1502.tape R1502.word (explicit_masks _) R1502.groups
      R1502.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1502.weights by decide +kernel]
        exact R1502.endpoints_ok) (sorted_of_strict _ R1502.strict)

theorem row1503 : RowHistogram (V2K14MovingAffine11.part11[7]) := by
  let r := V2K14MovingAffine11.part11[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1503.groups R1503.strict
  · rw [show r.sourceIndex = 1535 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1503.tape R1503.word (explicit_masks _) R1503.groups
      R1503.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1503.weights by decide +kernel]
        exact R1503.endpoints_ok) (sorted_of_strict _ R1503.strict)

theorem V2K14GroupRows187_covered : ∀ r ∈ V2K14MovingAffine11.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1496
  · exact row1497
  · exact row1498
  · exact row1499
  · exact row1500
  · exact row1501
  · exact row1502
  · exact row1503

end DistinctCycleLengths.V2K14Moving.GroupChecks
