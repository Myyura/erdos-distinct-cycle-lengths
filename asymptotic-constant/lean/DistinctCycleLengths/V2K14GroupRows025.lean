module
public import DistinctCycleLengths.V2K14MovingAffine01
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0200
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0201
public import DistinctCycleLengths.V2K14GroupEvidence0202
public import DistinctCycleLengths.V2K14GroupEvidence0203
public import DistinctCycleLengths.V2K14GroupEvidence0204
public import DistinctCycleLengths.V2K14GroupEvidence0205
public import DistinctCycleLengths.V2K14GroupEvidence0206
public import DistinctCycleLengths.V2K14GroupEvidence0207

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row200 : RowHistogram (V2K14MovingAffine01.part9[0]) := by
  let r := V2K14MovingAffine01.part9[0]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R200.groups R200.strict
  · rw [show r.sourceIndex = 231 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R200.tape R200.word (explicit_masks _) R200.groups
      R200.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R200.weights by decide +kernel]
        exact R200.endpoints_ok) (sorted_of_strict _ R200.strict)

theorem row201 : RowHistogram (V2K14MovingAffine01.part9[1]) := by
  let r := V2K14MovingAffine01.part9[1]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R201.groups R201.strict
  · rw [show r.sourceIndex = 232 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R201.tape R201.word (explicit_masks _) R201.groups
      R201.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R201.weights by decide +kernel]
        exact R201.endpoints_ok) (sorted_of_strict _ R201.strict)

theorem row202 : RowHistogram (V2K14MovingAffine01.part9[2]) := by
  let r := V2K14MovingAffine01.part9[2]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R202.groups R202.strict
  · rw [show r.sourceIndex = 233 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R202.tape R202.word (explicit_masks _) R202.groups
      R202.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R202.weights by decide +kernel]
        exact R202.endpoints_ok) (sorted_of_strict _ R202.strict)

theorem row203 : RowHistogram (V2K14MovingAffine01.part9[3]) := by
  let r := V2K14MovingAffine01.part9[3]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R203.groups R203.strict
  · rw [show r.sourceIndex = 234 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R203.tape R203.word (explicit_masks _) R203.groups
      R203.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R203.weights by decide +kernel]
        exact R203.endpoints_ok) (sorted_of_strict _ R203.strict)

theorem row204 : RowHistogram (V2K14MovingAffine01.part9[4]) := by
  let r := V2K14MovingAffine01.part9[4]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R204.groups R204.strict
  · rw [show r.sourceIndex = 235 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R204.tape R204.word (explicit_masks _) R204.groups
      R204.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R204.weights by decide +kernel]
        exact R204.endpoints_ok) (sorted_of_strict _ R204.strict)

theorem row205 : RowHistogram (V2K14MovingAffine01.part9[5]) := by
  let r := V2K14MovingAffine01.part9[5]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R205.groups R205.strict
  · rw [show r.sourceIndex = 236 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R205.tape R205.word (explicit_masks _) R205.groups
      R205.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R205.weights by decide +kernel]
        exact R205.endpoints_ok) (sorted_of_strict _ R205.strict)

theorem row206 : RowHistogram (V2K14MovingAffine01.part9[6]) := by
  let r := V2K14MovingAffine01.part9[6]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R206.groups R206.strict
  · rw [show r.sourceIndex = 237 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R206.tape R206.word (explicit_masks _) R206.groups
      R206.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R206.weights by decide +kernel]
        exact R206.endpoints_ok) (sorted_of_strict _ R206.strict)

theorem row207 : RowHistogram (V2K14MovingAffine01.part9[7]) := by
  let r := V2K14MovingAffine01.part9[7]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R207.groups R207.strict
  · rw [show r.sourceIndex = 238 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R207.tape R207.word (explicit_masks _) R207.groups
      R207.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R207.weights by decide +kernel]
        exact R207.endpoints_ok) (sorted_of_strict _ R207.strict)

theorem V2K14GroupRows025_covered : ∀ r ∈ V2K14MovingAffine01.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row200
  · exact row201
  · exact row202
  · exact row203
  · exact row204
  · exact row205
  · exact row206
  · exact row207

end DistinctCycleLengths.V2K14Moving.GroupChecks
