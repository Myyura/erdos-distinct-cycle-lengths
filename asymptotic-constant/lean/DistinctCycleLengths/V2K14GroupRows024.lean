module
public import DistinctCycleLengths.V2K14MovingAffine01
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0192
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0193
public import DistinctCycleLengths.V2K14GroupEvidence0194
public import DistinctCycleLengths.V2K14GroupEvidence0195
public import DistinctCycleLengths.V2K14GroupEvidence0196
public import DistinctCycleLengths.V2K14Shape34
public import DistinctCycleLengths.V2K14GroupEvidence0197
public import DistinctCycleLengths.V2K14GroupEvidence0198
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence0199
public import DistinctCycleLengths.V2K14Shape04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row192 : RowHistogram (V2K14MovingAffine01.part8[0]) := by
  let r := V2K14MovingAffine01.part8[0]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R192.groups R192.strict
  · rw [show r.sourceIndex = 223 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R192.tape R192.word (explicit_masks _) R192.groups
      R192.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R192.weights by decide +kernel]
        exact R192.endpoints_ok) (sorted_of_strict _ R192.strict)

theorem row193 : RowHistogram (V2K14MovingAffine01.part8[1]) := by
  let r := V2K14MovingAffine01.part8[1]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R193.groups R193.strict
  · rw [show r.sourceIndex = 224 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R193.tape R193.word (explicit_masks _) R193.groups
      R193.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R193.weights by decide +kernel]
        exact R193.endpoints_ok) (sorted_of_strict _ R193.strict)

theorem row194 : RowHistogram (V2K14MovingAffine01.part8[2]) := by
  let r := V2K14MovingAffine01.part8[2]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R194.groups R194.strict
  · rw [show r.sourceIndex = 225 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R194.tape R194.word (explicit_masks _) R194.groups
      R194.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R194.weights by decide +kernel]
        exact R194.endpoints_ok) (sorted_of_strict _ R194.strict)

theorem row195 : RowHistogram (V2K14MovingAffine01.part8[3]) := by
  let r := V2K14MovingAffine01.part8[3]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R195.groups R195.strict
  · rw [show r.sourceIndex = 226 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R195.tape R195.word (explicit_masks _) R195.groups
      R195.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R195.weights by decide +kernel]
        exact R195.endpoints_ok) (sorted_of_strict _ R195.strict)

theorem row196 : RowHistogram (V2K14MovingAffine01.part8[4]) := by
  let r := V2K14MovingAffine01.part8[4]
  let s := Spectra.shape137
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R196.groups R196.strict
  · rw [show r.sourceIndex = 227 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R196.tape R196.word (explicit_masks _) R196.groups
      R196.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R196.weights by decide +kernel]
        exact R196.endpoints_ok) (sorted_of_strict _ R196.strict)

theorem row197 : RowHistogram (V2K14MovingAffine01.part8[5]) := by
  let r := V2K14MovingAffine01.part8[5]
  let s := Spectra.shape137
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R197.groups R197.strict
  · rw [show r.sourceIndex = 228 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R197.tape R197.word (explicit_masks _) R197.groups
      R197.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R197.weights by decide +kernel]
        exact R197.endpoints_ok) (sorted_of_strict _ R197.strict)

theorem row198 : RowHistogram (V2K14MovingAffine01.part8[6]) := by
  let r := V2K14MovingAffine01.part8[6]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R198.groups R198.strict
  · rw [show r.sourceIndex = 229 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R198.tape R198.word (explicit_masks _) R198.groups
      R198.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R198.weights by decide +kernel]
        exact R198.endpoints_ok) (sorted_of_strict _ R198.strict)

theorem row199 : RowHistogram (V2K14MovingAffine01.part8[7]) := by
  let r := V2K14MovingAffine01.part8[7]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R199.groups R199.strict
  · rw [show r.sourceIndex = 230 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R199.tape R199.word (explicit_masks _) R199.groups
      R199.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R199.weights by decide +kernel]
        exact R199.endpoints_ok) (sorted_of_strict _ R199.strict)

theorem V2K14GroupRows024_covered : ∀ r ∈ V2K14MovingAffine01.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row192
  · exact row193
  · exact row194
  · exact row195
  · exact row196
  · exact row197
  · exact row198
  · exact row199

end DistinctCycleLengths.V2K14Moving.GroupChecks
