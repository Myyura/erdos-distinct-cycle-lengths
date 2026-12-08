module
public import DistinctCycleLengths.V2K14MovingAffine04
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0552
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence0553
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0554
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence0555
public import DistinctCycleLengths.V2K14GroupEvidence0556
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence0557
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0558
public import DistinctCycleLengths.V2K14GroupEvidence0559

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row552 : RowHistogram (V2K14MovingAffine04.part5[0]) := by
  let r := V2K14MovingAffine04.part5[0]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R552.groups R552.strict
  · rw [show r.sourceIndex = 583 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R552.tape R552.word (explicit_masks _) R552.groups
      R552.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R552.weights by decide +kernel]
        exact R552.endpoints_ok) (sorted_of_strict _ R552.strict)

theorem row553 : RowHistogram (V2K14MovingAffine04.part5[1]) := by
  let r := V2K14MovingAffine04.part5[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R553.groups R553.strict
  · rw [show r.sourceIndex = 584 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R553.tape R553.word (explicit_masks _) R553.groups
      R553.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R553.weights by decide +kernel]
        exact R553.endpoints_ok) (sorted_of_strict _ R553.strict)

theorem row554 : RowHistogram (V2K14MovingAffine04.part5[2]) := by
  let r := V2K14MovingAffine04.part5[2]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R554.groups R554.strict
  · rw [show r.sourceIndex = 585 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R554.tape R554.word (explicit_masks _) R554.groups
      R554.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R554.weights by decide +kernel]
        exact R554.endpoints_ok) (sorted_of_strict _ R554.strict)

theorem row555 : RowHistogram (V2K14MovingAffine04.part5[3]) := by
  let r := V2K14MovingAffine04.part5[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R555.groups R555.strict
  · rw [show r.sourceIndex = 586 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R555.tape R555.word (explicit_masks _) R555.groups
      R555.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R555.weights by decide +kernel]
        exact R555.endpoints_ok) (sorted_of_strict _ R555.strict)

theorem row556 : RowHistogram (V2K14MovingAffine04.part5[4]) := by
  let r := V2K14MovingAffine04.part5[4]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R556.groups R556.strict
  · rw [show r.sourceIndex = 587 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R556.tape R556.word (explicit_masks _) R556.groups
      R556.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R556.weights by decide +kernel]
        exact R556.endpoints_ok) (sorted_of_strict _ R556.strict)

theorem row557 : RowHistogram (V2K14MovingAffine04.part5[5]) := by
  let r := V2K14MovingAffine04.part5[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R557.groups R557.strict
  · rw [show r.sourceIndex = 588 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R557.tape R557.word (explicit_masks _) R557.groups
      R557.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R557.weights by decide +kernel]
        exact R557.endpoints_ok) (sorted_of_strict _ R557.strict)

theorem row558 : RowHistogram (V2K14MovingAffine04.part5[6]) := by
  let r := V2K14MovingAffine04.part5[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R558.groups R558.strict
  · rw [show r.sourceIndex = 589 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R558.tape R558.word (explicit_masks _) R558.groups
      R558.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R558.weights by decide +kernel]
        exact R558.endpoints_ok) (sorted_of_strict _ R558.strict)

theorem row559 : RowHistogram (V2K14MovingAffine04.part5[7]) := by
  let r := V2K14MovingAffine04.part5[7]
  let s := Spectra.shape68
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R559.groups R559.strict
  · rw [show r.sourceIndex = 590 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R559.tape R559.word (explicit_masks _) R559.groups
      R559.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R559.weights by decide +kernel]
        exact R559.endpoints_ok) (sorted_of_strict _ R559.strict)

theorem V2K14GroupRows069_covered : ∀ r ∈ V2K14MovingAffine04.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row552
  · exact row553
  · exact row554
  · exact row555
  · exact row556
  · exact row557
  · exact row558
  · exact row559

end DistinctCycleLengths.V2K14Moving.GroupChecks
