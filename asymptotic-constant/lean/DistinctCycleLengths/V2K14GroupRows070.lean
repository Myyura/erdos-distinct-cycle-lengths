module
public import DistinctCycleLengths.V2K14MovingAffine04
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0560
public import DistinctCycleLengths.V2K14Shape21
public import DistinctCycleLengths.V2K14GroupEvidence0561
public import DistinctCycleLengths.V2K14GroupEvidence0562
public import DistinctCycleLengths.V2K14Shape22
public import DistinctCycleLengths.V2K14GroupEvidence0563
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0564
public import DistinctCycleLengths.V2K14Shape05
public import DistinctCycleLengths.V2K14GroupEvidence0565
public import DistinctCycleLengths.V2K14GroupEvidence0566
public import DistinctCycleLengths.V2K14GroupEvidence0567

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row560 : RowHistogram (V2K14MovingAffine04.part6[0]) := by
  let r := V2K14MovingAffine04.part6[0]
  let s := Spectra.shape87
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R560.groups R560.strict
  · rw [show r.sourceIndex = 591 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R560.tape R560.word (explicit_masks _) R560.groups
      R560.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R560.weights by decide +kernel]
        exact R560.endpoints_ok) (sorted_of_strict _ R560.strict)

theorem row561 : RowHistogram (V2K14MovingAffine04.part6[1]) := by
  let r := V2K14MovingAffine04.part6[1]
  let s := Spectra.shape87
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R561.groups R561.strict
  · rw [show r.sourceIndex = 592 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R561.tape R561.word (explicit_masks _) R561.groups
      R561.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R561.weights by decide +kernel]
        exact R561.endpoints_ok) (sorted_of_strict _ R561.strict)

theorem row562 : RowHistogram (V2K14MovingAffine04.part6[2]) := by
  let r := V2K14MovingAffine04.part6[2]
  let s := Spectra.shape88
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R562.groups R562.strict
  · rw [show r.sourceIndex = 593 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R562.tape R562.word (explicit_masks _) R562.groups
      R562.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R562.weights by decide +kernel]
        exact R562.endpoints_ok) (sorted_of_strict _ R562.strict)

theorem row563 : RowHistogram (V2K14MovingAffine04.part6[3]) := by
  let r := V2K14MovingAffine04.part6[3]
  let s := Spectra.shape116
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R563.groups R563.strict
  · rw [show r.sourceIndex = 594 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R563.tape R563.word (explicit_masks _) R563.groups
      R563.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R563.weights by decide +kernel]
        exact R563.endpoints_ok) (sorted_of_strict _ R563.strict)

theorem row564 : RowHistogram (V2K14MovingAffine04.part6[4]) := by
  let r := V2K14MovingAffine04.part6[4]
  let s := Spectra.shape20
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R564.groups R564.strict
  · rw [show r.sourceIndex = 595 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R564.tape R564.word (explicit_masks _) R564.groups
      R564.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R564.weights by decide +kernel]
        exact R564.endpoints_ok) (sorted_of_strict _ R564.strict)

theorem row565 : RowHistogram (V2K14MovingAffine04.part6[5]) := by
  let r := V2K14MovingAffine04.part6[5]
  let s := Spectra.shape116
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R565.groups R565.strict
  · rw [show r.sourceIndex = 596 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R565.tape R565.word (explicit_masks _) R565.groups
      R565.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R565.weights by decide +kernel]
        exact R565.endpoints_ok) (sorted_of_strict _ R565.strict)

theorem row566 : RowHistogram (V2K14MovingAffine04.part6[6]) := by
  let r := V2K14MovingAffine04.part6[6]
  let s := Spectra.shape116
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R566.groups R566.strict
  · rw [show r.sourceIndex = 597 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R566.tape R566.word (explicit_masks _) R566.groups
      R566.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R566.weights by decide +kernel]
        exact R566.endpoints_ok) (sorted_of_strict _ R566.strict)

theorem row567 : RowHistogram (V2K14MovingAffine04.part6[7]) := by
  let r := V2K14MovingAffine04.part6[7]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R567.groups R567.strict
  · rw [show r.sourceIndex = 598 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R567.tape R567.word (explicit_masks _) R567.groups
      R567.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R567.weights by decide +kernel]
        exact R567.endpoints_ok) (sorted_of_strict _ R567.strict)

theorem V2K14GroupRows070_covered : ∀ r ∈ V2K14MovingAffine04.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row560
  · exact row561
  · exact row562
  · exact row563
  · exact row564
  · exact row565
  · exact row566
  · exact row567

end DistinctCycleLengths.V2K14Moving.GroupChecks
