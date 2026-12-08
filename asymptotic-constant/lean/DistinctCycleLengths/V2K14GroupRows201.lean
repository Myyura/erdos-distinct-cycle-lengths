module
public import DistinctCycleLengths.V2K14MovingAffine12
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1608
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence1609
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1610
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence1611
public import DistinctCycleLengths.V2K14Shape35
public import DistinctCycleLengths.V2K14GroupEvidence1612
public import DistinctCycleLengths.V2K14GroupEvidence1613
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1614
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence1615
public import DistinctCycleLengths.V2K14Shape39

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1608 : RowHistogram (V2K14MovingAffine12.part9[0]) := by
  let r := V2K14MovingAffine12.part9[0]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1608.groups R1608.strict
  · rw [show r.sourceIndex = 1652 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1608.tape R1608.word (explicit_masks _) R1608.groups
      R1608.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1608.weights by decide +kernel]
        exact R1608.endpoints_ok) (sorted_of_strict _ R1608.strict)

theorem row1609 : RowHistogram (V2K14MovingAffine12.part9[1]) := by
  let r := V2K14MovingAffine12.part9[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1609.groups R1609.strict
  · rw [show r.sourceIndex = 1653 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1609.tape R1609.word (explicit_masks _) R1609.groups
      R1609.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1609.weights by decide +kernel]
        exact R1609.endpoints_ok) (sorted_of_strict _ R1609.strict)

theorem row1610 : RowHistogram (V2K14MovingAffine12.part9[2]) := by
  let r := V2K14MovingAffine12.part9[2]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1610.groups R1610.strict
  · rw [show r.sourceIndex = 1654 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1610.tape R1610.word (explicit_masks _) R1610.groups
      R1610.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1610.weights by decide +kernel]
        exact R1610.endpoints_ok) (sorted_of_strict _ R1610.strict)

theorem row1611 : RowHistogram (V2K14MovingAffine12.part9[3]) := by
  let r := V2K14MovingAffine12.part9[3]
  let s := Spectra.shape143
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1611.groups R1611.strict
  · rw [show r.sourceIndex = 1655 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1611.tape R1611.word (explicit_masks _) R1611.groups
      R1611.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1611.weights by decide +kernel]
        exact R1611.endpoints_ok) (sorted_of_strict _ R1611.strict)

theorem row1612 : RowHistogram (V2K14MovingAffine12.part9[4]) := by
  let r := V2K14MovingAffine12.part9[4]
  let s := Spectra.shape143
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1612.groups R1612.strict
  · rw [show r.sourceIndex = 1656 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1612.tape R1612.word (explicit_masks _) R1612.groups
      R1612.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1612.weights by decide +kernel]
        exact R1612.endpoints_ok) (sorted_of_strict _ R1612.strict)

theorem row1613 : RowHistogram (V2K14MovingAffine12.part9[5]) := by
  let r := V2K14MovingAffine12.part9[5]
  let s := Spectra.shape71
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1613.groups R1613.strict
  · rw [show r.sourceIndex = 1657 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1613.tape R1613.word (explicit_masks _) R1613.groups
      R1613.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1613.weights by decide +kernel]
        exact R1613.endpoints_ok) (sorted_of_strict _ R1613.strict)

theorem row1614 : RowHistogram (V2K14MovingAffine12.part9[6]) := by
  let r := V2K14MovingAffine12.part9[6]
  let s := Spectra.shape83
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1614.groups R1614.strict
  · rw [show r.sourceIndex = 1658 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1614.tape R1614.word (explicit_masks _) R1614.groups
      R1614.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1614.weights by decide +kernel]
        exact R1614.endpoints_ok) (sorted_of_strict _ R1614.strict)

theorem row1615 : RowHistogram (V2K14MovingAffine12.part9[7]) := by
  let r := V2K14MovingAffine12.part9[7]
  let s := Spectra.shape157
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1615.groups R1615.strict
  · rw [show r.sourceIndex = 1659 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R1615.tape R1615.word (explicit_masks _) R1615.groups
      R1615.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1615.weights by decide +kernel]
        exact R1615.endpoints_ok) (sorted_of_strict _ R1615.strict)

theorem V2K14GroupRows201_covered : ∀ r ∈ V2K14MovingAffine12.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1608
  · exact row1609
  · exact row1610
  · exact row1611
  · exact row1612
  · exact row1613
  · exact row1614
  · exact row1615

end DistinctCycleLengths.V2K14Moving.GroupChecks
