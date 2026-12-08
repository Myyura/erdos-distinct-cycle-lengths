module
public import DistinctCycleLengths.V2K14MovingAffine11
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1528
public import DistinctCycleLengths.V2K14Shape35
public import DistinctCycleLengths.V2K14GroupEvidence1529
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence1530
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1531
public import DistinctCycleLengths.V2K14GroupEvidence1532
public import DistinctCycleLengths.V2K14GroupEvidence1533
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence1534
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence1535
public import DistinctCycleLengths.V2K14Shape40

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1528 : RowHistogram (V2K14MovingAffine11.part15[0]) := by
  let r := V2K14MovingAffine11.part15[0]
  let s := Spectra.shape143
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1528.groups R1528.strict
  · rw [show r.sourceIndex = 1560 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1528.tape R1528.word (explicit_masks _) R1528.groups
      R1528.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1528.weights by decide +kernel]
        exact R1528.endpoints_ok) (sorted_of_strict _ R1528.strict)

theorem row1529 : RowHistogram (V2K14MovingAffine11.part15[1]) := by
  let r := V2K14MovingAffine11.part15[1]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1529.groups R1529.strict
  · rw [show r.sourceIndex = 1561 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1529.tape R1529.word (explicit_masks _) R1529.groups
      R1529.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1529.weights by decide +kernel]
        exact R1529.endpoints_ok) (sorted_of_strict _ R1529.strict)

theorem row1530 : RowHistogram (V2K14MovingAffine11.part15[2]) := by
  let r := V2K14MovingAffine11.part15[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1530.groups R1530.strict
  · rw [show r.sourceIndex = 1562 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1530.tape R1530.word (explicit_masks _) R1530.groups
      R1530.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1530.weights by decide +kernel]
        exact R1530.endpoints_ok) (sorted_of_strict _ R1530.strict)

theorem row1531 : RowHistogram (V2K14MovingAffine11.part15[3]) := by
  let r := V2K14MovingAffine11.part15[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1531.groups R1531.strict
  · rw [show r.sourceIndex = 1563 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1531.tape R1531.word (explicit_masks _) R1531.groups
      R1531.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1531.weights by decide +kernel]
        exact R1531.endpoints_ok) (sorted_of_strict _ R1531.strict)

theorem row1532 : RowHistogram (V2K14MovingAffine11.part15[4]) := by
  let r := V2K14MovingAffine11.part15[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1532.groups R1532.strict
  · rw [show r.sourceIndex = 1564 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1532.tape R1532.word (explicit_masks _) R1532.groups
      R1532.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1532.weights by decide +kernel]
        exact R1532.endpoints_ok) (sorted_of_strict _ R1532.strict)

theorem row1533 : RowHistogram (V2K14MovingAffine11.part15[5]) := by
  let r := V2K14MovingAffine11.part15[5]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1533.groups R1533.strict
  · rw [show r.sourceIndex = 1565 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1533.tape R1533.word (explicit_masks _) R1533.groups
      R1533.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1533.weights by decide +kernel]
        exact R1533.endpoints_ok) (sorted_of_strict _ R1533.strict)

theorem row1534 : RowHistogram (V2K14MovingAffine11.part15[6]) := by
  let r := V2K14MovingAffine11.part15[6]
  let s := Spectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1534.groups R1534.strict
  · rw [show r.sourceIndex = 1566 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1534.tape R1534.word (explicit_masks _) R1534.groups
      R1534.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1534.weights by decide +kernel]
        exact R1534.endpoints_ok) (sorted_of_strict _ R1534.strict)

theorem row1535 : RowHistogram (V2K14MovingAffine11.part15[7]) := by
  let r := V2K14MovingAffine11.part15[7]
  let s := Spectra.shape160
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1535.groups R1535.strict
  · rw [show r.sourceIndex = 1567 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R1535.tape R1535.word (explicit_masks _) R1535.groups
      R1535.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1535.weights by decide +kernel]
        exact R1535.endpoints_ok) (sorted_of_strict _ R1535.strict)

theorem V2K14GroupRows191_covered : ∀ r ∈ V2K14MovingAffine11.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1528
  · exact row1529
  · exact row1530
  · exact row1531
  · exact row1532
  · exact row1533
  · exact row1534
  · exact row1535

end DistinctCycleLengths.V2K14Moving.GroupChecks
