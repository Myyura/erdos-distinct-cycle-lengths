module
public import DistinctCycleLengths.V2K14MovingAffine04
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0584
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence0585
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0586
public import DistinctCycleLengths.V2K14GroupEvidence0587
public import DistinctCycleLengths.V2K14GroupEvidence0588
public import DistinctCycleLengths.V2K14GroupEvidence0589
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0590
public import DistinctCycleLengths.V2K14Shape13
public import DistinctCycleLengths.V2K14GroupEvidence0591

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row584 : RowHistogram (V2K14MovingAffine04.part9[0]) := by
  let r := V2K14MovingAffine04.part9[0]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R584.groups R584.strict
  · rw [show r.sourceIndex = 615 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R584.tape R584.word (explicit_masks _) R584.groups
      R584.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R584.weights by decide +kernel]
        exact R584.endpoints_ok) (sorted_of_strict _ R584.strict)

theorem row585 : RowHistogram (V2K14MovingAffine04.part9[1]) := by
  let r := V2K14MovingAffine04.part9[1]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R585.groups R585.strict
  · rw [show r.sourceIndex = 616 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R585.tape R585.word (explicit_masks _) R585.groups
      R585.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R585.weights by decide +kernel]
        exact R585.endpoints_ok) (sorted_of_strict _ R585.strict)

theorem row586 : RowHistogram (V2K14MovingAffine04.part9[2]) := by
  let r := V2K14MovingAffine04.part9[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R586.groups R586.strict
  · rw [show r.sourceIndex = 617 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R586.tape R586.word (explicit_masks _) R586.groups
      R586.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R586.weights by decide +kernel]
        exact R586.endpoints_ok) (sorted_of_strict _ R586.strict)

theorem row587 : RowHistogram (V2K14MovingAffine04.part9[3]) := by
  let r := V2K14MovingAffine04.part9[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R587.groups R587.strict
  · rw [show r.sourceIndex = 618 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R587.tape R587.word (explicit_masks _) R587.groups
      R587.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R587.weights by decide +kernel]
        exact R587.endpoints_ok) (sorted_of_strict _ R587.strict)

theorem row588 : RowHistogram (V2K14MovingAffine04.part9[4]) := by
  let r := V2K14MovingAffine04.part9[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R588.groups R588.strict
  · rw [show r.sourceIndex = 619 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R588.tape R588.word (explicit_masks _) R588.groups
      R588.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R588.weights by decide +kernel]
        exact R588.endpoints_ok) (sorted_of_strict _ R588.strict)

theorem row589 : RowHistogram (V2K14MovingAffine04.part9[5]) := by
  let r := V2K14MovingAffine04.part9[5]
  let s := Spectra.shape117
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R589.groups R589.strict
  · rw [show r.sourceIndex = 620 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R589.tape R589.word (explicit_masks _) R589.groups
      R589.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R589.weights by decide +kernel]
        exact R589.endpoints_ok) (sorted_of_strict _ R589.strict)

theorem row590 : RowHistogram (V2K14MovingAffine04.part9[6]) := by
  let r := V2K14MovingAffine04.part9[6]
  let s := Spectra.shape55
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R590.groups R590.strict
  · rw [show r.sourceIndex = 621 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R590.tape R590.word (explicit_masks _) R590.groups
      R590.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R590.weights by decide +kernel]
        exact R590.endpoints_ok) (sorted_of_strict _ R590.strict)

theorem row591 : RowHistogram (V2K14MovingAffine04.part9[7]) := by
  let r := V2K14MovingAffine04.part9[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R591.groups R591.strict
  · rw [show r.sourceIndex = 622 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R591.tape R591.word (explicit_masks _) R591.groups
      R591.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R591.weights by decide +kernel]
        exact R591.endpoints_ok) (sorted_of_strict _ R591.strict)

theorem V2K14GroupRows073_covered : ∀ r ∈ V2K14MovingAffine04.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row584
  · exact row585
  · exact row586
  · exact row587
  · exact row588
  · exact row589
  · exact row590
  · exact row591

end DistinctCycleLengths.V2K14Moving.GroupChecks
