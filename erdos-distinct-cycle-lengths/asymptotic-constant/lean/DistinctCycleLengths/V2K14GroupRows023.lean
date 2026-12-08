module
public import DistinctCycleLengths.V2K14MovingAffine01
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0184
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0185
public import DistinctCycleLengths.V2K14GroupEvidence0186
public import DistinctCycleLengths.V2K14GroupEvidence0187
public import DistinctCycleLengths.V2K14GroupEvidence0188
public import DistinctCycleLengths.V2K14GroupEvidence0189
public import DistinctCycleLengths.V2K14GroupEvidence0190
public import DistinctCycleLengths.V2K14GroupEvidence0191

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row184 : RowHistogram (V2K14MovingAffine01.part7[0]) := by
  let r := V2K14MovingAffine01.part7[0]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R184.groups R184.strict
  · rw [show r.sourceIndex = 215 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R184.tape R184.word (explicit_masks _) R184.groups
      R184.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R184.weights by decide +kernel]
        exact R184.endpoints_ok) (sorted_of_strict _ R184.strict)

theorem row185 : RowHistogram (V2K14MovingAffine01.part7[1]) := by
  let r := V2K14MovingAffine01.part7[1]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R185.groups R185.strict
  · rw [show r.sourceIndex = 216 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R185.tape R185.word (explicit_masks _) R185.groups
      R185.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R185.weights by decide +kernel]
        exact R185.endpoints_ok) (sorted_of_strict _ R185.strict)

theorem row186 : RowHistogram (V2K14MovingAffine01.part7[2]) := by
  let r := V2K14MovingAffine01.part7[2]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R186.groups R186.strict
  · rw [show r.sourceIndex = 217 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R186.tape R186.word (explicit_masks _) R186.groups
      R186.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R186.weights by decide +kernel]
        exact R186.endpoints_ok) (sorted_of_strict _ R186.strict)

theorem row187 : RowHistogram (V2K14MovingAffine01.part7[3]) := by
  let r := V2K14MovingAffine01.part7[3]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R187.groups R187.strict
  · rw [show r.sourceIndex = 218 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R187.tape R187.word (explicit_masks _) R187.groups
      R187.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R187.weights by decide +kernel]
        exact R187.endpoints_ok) (sorted_of_strict _ R187.strict)

theorem row188 : RowHistogram (V2K14MovingAffine01.part7[4]) := by
  let r := V2K14MovingAffine01.part7[4]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R188.groups R188.strict
  · rw [show r.sourceIndex = 219 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R188.tape R188.word (explicit_masks _) R188.groups
      R188.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R188.weights by decide +kernel]
        exact R188.endpoints_ok) (sorted_of_strict _ R188.strict)

theorem row189 : RowHistogram (V2K14MovingAffine01.part7[5]) := by
  let r := V2K14MovingAffine01.part7[5]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R189.groups R189.strict
  · rw [show r.sourceIndex = 220 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R189.tape R189.word (explicit_masks _) R189.groups
      R189.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R189.weights by decide +kernel]
        exact R189.endpoints_ok) (sorted_of_strict _ R189.strict)

theorem row190 : RowHistogram (V2K14MovingAffine01.part7[6]) := by
  let r := V2K14MovingAffine01.part7[6]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R190.groups R190.strict
  · rw [show r.sourceIndex = 221 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R190.tape R190.word (explicit_masks _) R190.groups
      R190.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R190.weights by decide +kernel]
        exact R190.endpoints_ok) (sorted_of_strict _ R190.strict)

theorem row191 : RowHistogram (V2K14MovingAffine01.part7[7]) := by
  let r := V2K14MovingAffine01.part7[7]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R191.groups R191.strict
  · rw [show r.sourceIndex = 222 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R191.tape R191.word (explicit_masks _) R191.groups
      R191.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R191.weights by decide +kernel]
        exact R191.endpoints_ok) (sorted_of_strict _ R191.strict)

theorem V2K14GroupRows023_covered : ∀ r ∈ V2K14MovingAffine01.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row184
  · exact row185
  · exact row186
  · exact row187
  · exact row188
  · exact row189
  · exact row190
  · exact row191

end DistinctCycleLengths.V2K14Moving.GroupChecks
