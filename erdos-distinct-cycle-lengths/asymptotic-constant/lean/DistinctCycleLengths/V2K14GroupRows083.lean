module
public import DistinctCycleLengths.V2K14MovingAffine05
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0664
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0665
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0666
public import DistinctCycleLengths.V2K14GroupEvidence0667
public import DistinctCycleLengths.V2K14GroupEvidence0668
public import DistinctCycleLengths.V2K14GroupEvidence0669
public import DistinctCycleLengths.V2K14GroupEvidence0670
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0671
public import DistinctCycleLengths.V2K14Shape04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row664 : RowHistogram (V2K14MovingAffine05.part3[0]) := by
  let r := V2K14MovingAffine05.part3[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R664.groups R664.strict
  · rw [show r.sourceIndex = 695 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R664.tape R664.word (explicit_masks _) R664.groups
      R664.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R664.weights by decide +kernel]
        exact R664.endpoints_ok) (sorted_of_strict _ R664.strict)

theorem row665 : RowHistogram (V2K14MovingAffine05.part3[1]) := by
  let r := V2K14MovingAffine05.part3[1]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R665.groups R665.strict
  · rw [show r.sourceIndex = 696 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R665.tape R665.word (explicit_masks _) R665.groups
      R665.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R665.weights by decide +kernel]
        exact R665.endpoints_ok) (sorted_of_strict _ R665.strict)

theorem row666 : RowHistogram (V2K14MovingAffine05.part3[2]) := by
  let r := V2K14MovingAffine05.part3[2]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R666.groups R666.strict
  · rw [show r.sourceIndex = 697 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R666.tape R666.word (explicit_masks _) R666.groups
      R666.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R666.weights by decide +kernel]
        exact R666.endpoints_ok) (sorted_of_strict _ R666.strict)

theorem row667 : RowHistogram (V2K14MovingAffine05.part3[3]) := by
  let r := V2K14MovingAffine05.part3[3]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R667.groups R667.strict
  · rw [show r.sourceIndex = 698 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R667.tape R667.word (explicit_masks _) R667.groups
      R667.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R667.weights by decide +kernel]
        exact R667.endpoints_ok) (sorted_of_strict _ R667.strict)

theorem row668 : RowHistogram (V2K14MovingAffine05.part3[4]) := by
  let r := V2K14MovingAffine05.part3[4]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R668.groups R668.strict
  · rw [show r.sourceIndex = 699 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R668.tape R668.word (explicit_masks _) R668.groups
      R668.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R668.weights by decide +kernel]
        exact R668.endpoints_ok) (sorted_of_strict _ R668.strict)

theorem row669 : RowHistogram (V2K14MovingAffine05.part3[5]) := by
  let r := V2K14MovingAffine05.part3[5]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R669.groups R669.strict
  · rw [show r.sourceIndex = 700 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R669.tape R669.word (explicit_masks _) R669.groups
      R669.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R669.weights by decide +kernel]
        exact R669.endpoints_ok) (sorted_of_strict _ R669.strict)

theorem row670 : RowHistogram (V2K14MovingAffine05.part3[6]) := by
  let r := V2K14MovingAffine05.part3[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R670.groups R670.strict
  · rw [show r.sourceIndex = 701 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R670.tape R670.word (explicit_masks _) R670.groups
      R670.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R670.weights by decide +kernel]
        exact R670.endpoints_ok) (sorted_of_strict _ R670.strict)

theorem row671 : RowHistogram (V2K14MovingAffine05.part3[7]) := by
  let r := V2K14MovingAffine05.part3[7]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R671.groups R671.strict
  · rw [show r.sourceIndex = 702 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R671.tape R671.word (explicit_masks _) R671.groups
      R671.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R671.weights by decide +kernel]
        exact R671.endpoints_ok) (sorted_of_strict _ R671.strict)

theorem V2K14GroupRows083_covered : ∀ r ∈ V2K14MovingAffine05.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row664
  · exact row665
  · exact row666
  · exact row667
  · exact row668
  · exact row669
  · exact row670
  · exact row671

end DistinctCycleLengths.V2K14Moving.GroupChecks
