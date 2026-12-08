module
public import DistinctCycleLengths.V2K14MovingAffine01
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0152
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0153
public import DistinctCycleLengths.V2K14GroupEvidence0154
public import DistinctCycleLengths.V2K14GroupEvidence0155
public import DistinctCycleLengths.V2K14GroupEvidence0156
public import DistinctCycleLengths.V2K14GroupEvidence0157
public import DistinctCycleLengths.V2K14GroupEvidence0158
public import DistinctCycleLengths.V2K14GroupEvidence0159

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row152 : RowHistogram (V2K14MovingAffine01.part3[0]) := by
  let r := V2K14MovingAffine01.part3[0]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R152.groups R152.strict
  · rw [show r.sourceIndex = 183 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R152.tape R152.word (explicit_masks _) R152.groups
      R152.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R152.weights by decide +kernel]
        exact R152.endpoints_ok) (sorted_of_strict _ R152.strict)

theorem row153 : RowHistogram (V2K14MovingAffine01.part3[1]) := by
  let r := V2K14MovingAffine01.part3[1]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R153.groups R153.strict
  · rw [show r.sourceIndex = 184 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R153.tape R153.word (explicit_masks _) R153.groups
      R153.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R153.weights by decide +kernel]
        exact R153.endpoints_ok) (sorted_of_strict _ R153.strict)

theorem row154 : RowHistogram (V2K14MovingAffine01.part3[2]) := by
  let r := V2K14MovingAffine01.part3[2]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R154.groups R154.strict
  · rw [show r.sourceIndex = 185 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R154.tape R154.word (explicit_masks _) R154.groups
      R154.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R154.weights by decide +kernel]
        exact R154.endpoints_ok) (sorted_of_strict _ R154.strict)

theorem row155 : RowHistogram (V2K14MovingAffine01.part3[3]) := by
  let r := V2K14MovingAffine01.part3[3]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R155.groups R155.strict
  · rw [show r.sourceIndex = 186 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R155.tape R155.word (explicit_masks _) R155.groups
      R155.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R155.weights by decide +kernel]
        exact R155.endpoints_ok) (sorted_of_strict _ R155.strict)

theorem row156 : RowHistogram (V2K14MovingAffine01.part3[4]) := by
  let r := V2K14MovingAffine01.part3[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R156.groups R156.strict
  · rw [show r.sourceIndex = 187 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R156.tape R156.word (explicit_masks _) R156.groups
      R156.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R156.weights by decide +kernel]
        exact R156.endpoints_ok) (sorted_of_strict _ R156.strict)

theorem row157 : RowHistogram (V2K14MovingAffine01.part3[5]) := by
  let r := V2K14MovingAffine01.part3[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R157.groups R157.strict
  · rw [show r.sourceIndex = 188 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R157.tape R157.word (explicit_masks _) R157.groups
      R157.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R157.weights by decide +kernel]
        exact R157.endpoints_ok) (sorted_of_strict _ R157.strict)

theorem row158 : RowHistogram (V2K14MovingAffine01.part3[6]) := by
  let r := V2K14MovingAffine01.part3[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R158.groups R158.strict
  · rw [show r.sourceIndex = 189 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R158.tape R158.word (explicit_masks _) R158.groups
      R158.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R158.weights by decide +kernel]
        exact R158.endpoints_ok) (sorted_of_strict _ R158.strict)

theorem row159 : RowHistogram (V2K14MovingAffine01.part3[7]) := by
  let r := V2K14MovingAffine01.part3[7]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R159.groups R159.strict
  · rw [show r.sourceIndex = 190 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R159.tape R159.word (explicit_masks _) R159.groups
      R159.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R159.weights by decide +kernel]
        exact R159.endpoints_ok) (sorted_of_strict _ R159.strict)

theorem V2K14GroupRows019_covered : ∀ r ∈ V2K14MovingAffine01.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row152
  · exact row153
  · exact row154
  · exact row155
  · exact row156
  · exact row157
  · exact row158
  · exact row159

end DistinctCycleLengths.V2K14Moving.GroupChecks
