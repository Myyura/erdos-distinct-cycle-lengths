module
public import DistinctCycleLengths.V2K14MovingAffine04
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0576
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0577
public import DistinctCycleLengths.V2K14GroupEvidence0578
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0579
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence0580
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence0581
public import DistinctCycleLengths.V2K14GroupEvidence0582
public import DistinctCycleLengths.V2K14Shape01
public import DistinctCycleLengths.V2K14GroupEvidence0583

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row576 : RowHistogram (V2K14MovingAffine04.part8[0]) := by
  let r := V2K14MovingAffine04.part8[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R576.groups R576.strict
  · rw [show r.sourceIndex = 607 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R576.tape R576.word (explicit_masks _) R576.groups
      R576.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R576.weights by decide +kernel]
        exact R576.endpoints_ok) (sorted_of_strict _ R576.strict)

theorem row577 : RowHistogram (V2K14MovingAffine04.part8[1]) := by
  let r := V2K14MovingAffine04.part8[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R577.groups R577.strict
  · rw [show r.sourceIndex = 608 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R577.tape R577.word (explicit_masks _) R577.groups
      R577.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R577.weights by decide +kernel]
        exact R577.endpoints_ok) (sorted_of_strict _ R577.strict)

theorem row578 : RowHistogram (V2K14MovingAffine04.part8[2]) := by
  let r := V2K14MovingAffine04.part8[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R578.groups R578.strict
  · rw [show r.sourceIndex = 609 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R578.tape R578.word (explicit_masks _) R578.groups
      R578.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R578.weights by decide +kernel]
        exact R578.endpoints_ok) (sorted_of_strict _ R578.strict)

theorem row579 : RowHistogram (V2K14MovingAffine04.part8[3]) := by
  let r := V2K14MovingAffine04.part8[3]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R579.groups R579.strict
  · rw [show r.sourceIndex = 610 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R579.tape R579.word (explicit_masks _) R579.groups
      R579.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R579.weights by decide +kernel]
        exact R579.endpoints_ok) (sorted_of_strict _ R579.strict)

theorem row580 : RowHistogram (V2K14MovingAffine04.part8[4]) := by
  let r := V2K14MovingAffine04.part8[4]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R580.groups R580.strict
  · rw [show r.sourceIndex = 611 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R580.tape R580.word (explicit_masks _) R580.groups
      R580.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R580.weights by decide +kernel]
        exact R580.endpoints_ok) (sorted_of_strict _ R580.strict)

theorem row581 : RowHistogram (V2K14MovingAffine04.part8[5]) := by
  let r := V2K14MovingAffine04.part8[5]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R581.groups R581.strict
  · rw [show r.sourceIndex = 612 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R581.tape R581.word (explicit_masks _) R581.groups
      R581.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R581.weights by decide +kernel]
        exact R581.endpoints_ok) (sorted_of_strict _ R581.strict)

theorem row582 : RowHistogram (V2K14MovingAffine04.part8[6]) := by
  let r := V2K14MovingAffine04.part8[6]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R582.groups R582.strict
  · rw [show r.sourceIndex = 613 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R582.tape R582.word (explicit_masks _) R582.groups
      R582.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R582.weights by decide +kernel]
        exact R582.endpoints_ok) (sorted_of_strict _ R582.strict)

theorem row583 : RowHistogram (V2K14MovingAffine04.part8[7]) := by
  let r := V2K14MovingAffine04.part8[7]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R583.groups R583.strict
  · rw [show r.sourceIndex = 614 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R583.tape R583.word (explicit_masks _) R583.groups
      R583.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R583.weights by decide +kernel]
        exact R583.endpoints_ok) (sorted_of_strict _ R583.strict)

theorem V2K14GroupRows072_covered : ∀ r ∈ V2K14MovingAffine04.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row576
  · exact row577
  · exact row578
  · exact row579
  · exact row580
  · exact row581
  · exact row582
  · exact row583

end DistinctCycleLengths.V2K14Moving.GroupChecks
