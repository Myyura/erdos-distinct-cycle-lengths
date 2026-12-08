module
public import DistinctCycleLengths.V2K14MovingAffine04
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0616
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0617
public import DistinctCycleLengths.V2K14Shape14
public import DistinctCycleLengths.V2K14GroupEvidence0618
public import DistinctCycleLengths.V2K14GroupEvidence0619
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0620
public import DistinctCycleLengths.V2K14GroupEvidence0621
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0622
public import DistinctCycleLengths.V2K14Shape11
public import DistinctCycleLengths.V2K14GroupEvidence0623

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row616 : RowHistogram (V2K14MovingAffine04.part13[0]) := by
  let r := V2K14MovingAffine04.part13[0]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R616.groups R616.strict
  · rw [show r.sourceIndex = 647 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R616.tape R616.word (explicit_masks _) R616.groups
      R616.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R616.weights by decide +kernel]
        exact R616.endpoints_ok) (sorted_of_strict _ R616.strict)

theorem row617 : RowHistogram (V2K14MovingAffine04.part13[1]) := by
  let r := V2K14MovingAffine04.part13[1]
  let s := Spectra.shape59
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R617.groups R617.strict
  · rw [show r.sourceIndex = 648 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R617.tape R617.word (explicit_masks _) R617.groups
      R617.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R617.weights by decide +kernel]
        exact R617.endpoints_ok) (sorted_of_strict _ R617.strict)

theorem row618 : RowHistogram (V2K14MovingAffine04.part13[2]) := by
  let r := V2K14MovingAffine04.part13[2]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R618.groups R618.strict
  · rw [show r.sourceIndex = 649 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R618.tape R618.word (explicit_masks _) R618.groups
      R618.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R618.weights by decide +kernel]
        exact R618.endpoints_ok) (sorted_of_strict _ R618.strict)

theorem row619 : RowHistogram (V2K14MovingAffine04.part13[3]) := by
  let r := V2K14MovingAffine04.part13[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R619.groups R619.strict
  · rw [show r.sourceIndex = 650 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R619.tape R619.word (explicit_masks _) R619.groups
      R619.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R619.weights by decide +kernel]
        exact R619.endpoints_ok) (sorted_of_strict _ R619.strict)

theorem row620 : RowHistogram (V2K14MovingAffine04.part13[4]) := by
  let r := V2K14MovingAffine04.part13[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R620.groups R620.strict
  · rw [show r.sourceIndex = 651 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R620.tape R620.word (explicit_masks _) R620.groups
      R620.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R620.weights by decide +kernel]
        exact R620.endpoints_ok) (sorted_of_strict _ R620.strict)

theorem row621 : RowHistogram (V2K14MovingAffine04.part13[5]) := by
  let r := V2K14MovingAffine04.part13[5]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R621.groups R621.strict
  · rw [show r.sourceIndex = 652 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R621.tape R621.word (explicit_masks _) R621.groups
      R621.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R621.weights by decide +kernel]
        exact R621.endpoints_ok) (sorted_of_strict _ R621.strict)

theorem row622 : RowHistogram (V2K14MovingAffine04.part13[6]) := by
  let r := V2K14MovingAffine04.part13[6]
  let s := Spectra.shape44
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R622.groups R622.strict
  · rw [show r.sourceIndex = 653 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R622.tape R622.word (explicit_masks _) R622.groups
      R622.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R622.weights by decide +kernel]
        exact R622.endpoints_ok) (sorted_of_strict _ R622.strict)

theorem row623 : RowHistogram (V2K14MovingAffine04.part13[7]) := by
  let r := V2K14MovingAffine04.part13[7]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R623.groups R623.strict
  · rw [show r.sourceIndex = 654 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R623.tape R623.word (explicit_masks _) R623.groups
      R623.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R623.weights by decide +kernel]
        exact R623.endpoints_ok) (sorted_of_strict _ R623.strict)

theorem V2K14GroupRows077_covered : ∀ r ∈ V2K14MovingAffine04.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row616
  · exact row617
  · exact row618
  · exact row619
  · exact row620
  · exact row621
  · exact row622
  · exact row623

end DistinctCycleLengths.V2K14Moving.GroupChecks
