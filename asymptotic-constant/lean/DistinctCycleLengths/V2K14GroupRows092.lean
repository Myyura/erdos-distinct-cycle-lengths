module
public import DistinctCycleLengths.V2K14MovingAffine05
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0736
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0737
public import DistinctCycleLengths.V2K14GroupEvidence0738
public import DistinctCycleLengths.V2K14GroupEvidence0739
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0740
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0741
public import DistinctCycleLengths.V2K14GroupEvidence0742
public import DistinctCycleLengths.V2K14GroupEvidence0743

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row736 : RowHistogram (V2K14MovingAffine05.part12[0]) := by
  let r := V2K14MovingAffine05.part12[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R736.groups R736.strict
  · rw [show r.sourceIndex = 767 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R736.tape R736.word (explicit_masks _) R736.groups
      R736.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R736.weights by decide +kernel]
        exact R736.endpoints_ok) (sorted_of_strict _ R736.strict)

theorem row737 : RowHistogram (V2K14MovingAffine05.part12[1]) := by
  let r := V2K14MovingAffine05.part12[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R737.groups R737.strict
  · rw [show r.sourceIndex = 768 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R737.tape R737.word (explicit_masks _) R737.groups
      R737.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R737.weights by decide +kernel]
        exact R737.endpoints_ok) (sorted_of_strict _ R737.strict)

theorem row738 : RowHistogram (V2K14MovingAffine05.part12[2]) := by
  let r := V2K14MovingAffine05.part12[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R738.groups R738.strict
  · rw [show r.sourceIndex = 769 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R738.tape R738.word (explicit_masks _) R738.groups
      R738.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R738.weights by decide +kernel]
        exact R738.endpoints_ok) (sorted_of_strict _ R738.strict)

theorem row739 : RowHistogram (V2K14MovingAffine05.part12[3]) := by
  let r := V2K14MovingAffine05.part12[3]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R739.groups R739.strict
  · rw [show r.sourceIndex = 770 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R739.tape R739.word (explicit_masks _) R739.groups
      R739.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R739.weights by decide +kernel]
        exact R739.endpoints_ok) (sorted_of_strict _ R739.strict)

theorem row740 : RowHistogram (V2K14MovingAffine05.part12[4]) := by
  let r := V2K14MovingAffine05.part12[4]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R740.groups R740.strict
  · rw [show r.sourceIndex = 771 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R740.tape R740.word (explicit_masks _) R740.groups
      R740.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R740.weights by decide +kernel]
        exact R740.endpoints_ok) (sorted_of_strict _ R740.strict)

theorem row741 : RowHistogram (V2K14MovingAffine05.part12[5]) := by
  let r := V2K14MovingAffine05.part12[5]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R741.groups R741.strict
  · rw [show r.sourceIndex = 772 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R741.tape R741.word (explicit_masks _) R741.groups
      R741.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R741.weights by decide +kernel]
        exact R741.endpoints_ok) (sorted_of_strict _ R741.strict)

theorem row742 : RowHistogram (V2K14MovingAffine05.part12[6]) := by
  let r := V2K14MovingAffine05.part12[6]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R742.groups R742.strict
  · rw [show r.sourceIndex = 773 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R742.tape R742.word (explicit_masks _) R742.groups
      R742.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R742.weights by decide +kernel]
        exact R742.endpoints_ok) (sorted_of_strict _ R742.strict)

theorem row743 : RowHistogram (V2K14MovingAffine05.part12[7]) := by
  let r := V2K14MovingAffine05.part12[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R743.groups R743.strict
  · rw [show r.sourceIndex = 774 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R743.tape R743.word (explicit_masks _) R743.groups
      R743.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R743.weights by decide +kernel]
        exact R743.endpoints_ok) (sorted_of_strict _ R743.strict)

theorem V2K14GroupRows092_covered : ∀ r ∈ V2K14MovingAffine05.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row736
  · exact row737
  · exact row738
  · exact row739
  · exact row740
  · exact row741
  · exact row742
  · exact row743

end DistinctCycleLengths.V2K14Moving.GroupChecks
