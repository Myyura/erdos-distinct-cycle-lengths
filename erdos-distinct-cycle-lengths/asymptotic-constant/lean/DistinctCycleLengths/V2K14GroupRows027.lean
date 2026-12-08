module
public import DistinctCycleLengths.V2K14MovingAffine01
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0216
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0217
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0218
public import DistinctCycleLengths.V2K14Shape15
public import DistinctCycleLengths.V2K14GroupEvidence0219
public import DistinctCycleLengths.V2K14GroupEvidence0220
public import DistinctCycleLengths.V2K14Shape22
public import DistinctCycleLengths.V2K14GroupEvidence0221
public import DistinctCycleLengths.V2K14GroupEvidence0222
public import DistinctCycleLengths.V2K14GroupEvidence0223
public import DistinctCycleLengths.V2K14Shape31

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row216 : RowHistogram (V2K14MovingAffine01.part11[0]) := by
  let r := V2K14MovingAffine01.part11[0]
  let s := Spectra.shape18
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R216.groups R216.strict
  · rw [show r.sourceIndex = 247 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R216.tape R216.word (explicit_masks _) R216.groups
      R216.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R216.weights by decide +kernel]
        exact R216.endpoints_ok) (sorted_of_strict _ R216.strict)

theorem row217 : RowHistogram (V2K14MovingAffine01.part11[1]) := by
  let r := V2K14MovingAffine01.part11[1]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R217.groups R217.strict
  · rw [show r.sourceIndex = 248 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R217.tape R217.word (explicit_masks _) R217.groups
      R217.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R217.weights by decide +kernel]
        exact R217.endpoints_ok) (sorted_of_strict _ R217.strict)

theorem row218 : RowHistogram (V2K14MovingAffine01.part11[2]) := by
  let r := V2K14MovingAffine01.part11[2]
  let s := Spectra.shape60
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R218.groups R218.strict
  · rw [show r.sourceIndex = 249 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R218.tape R218.word (explicit_masks _) R218.groups
      R218.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R218.weights by decide +kernel]
        exact R218.endpoints_ok) (sorted_of_strict _ R218.strict)

theorem row219 : RowHistogram (V2K14MovingAffine01.part11[3]) := by
  let r := V2K14MovingAffine01.part11[3]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R219.groups R219.strict
  · rw [show r.sourceIndex = 250 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R219.tape R219.word (explicit_masks _) R219.groups
      R219.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R219.weights by decide +kernel]
        exact R219.endpoints_ok) (sorted_of_strict _ R219.strict)

theorem row220 : RowHistogram (V2K14MovingAffine01.part11[4]) := by
  let r := V2K14MovingAffine01.part11[4]
  let s := Spectra.shape90
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R220.groups R220.strict
  · rw [show r.sourceIndex = 251 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R220.tape R220.word (explicit_masks _) R220.groups
      R220.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R220.weights by decide +kernel]
        exact R220.endpoints_ok) (sorted_of_strict _ R220.strict)

theorem row221 : RowHistogram (V2K14MovingAffine01.part11[5]) := by
  let r := V2K14MovingAffine01.part11[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R221.groups R221.strict
  · rw [show r.sourceIndex = 252 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R221.tape R221.word (explicit_masks _) R221.groups
      R221.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R221.weights by decide +kernel]
        exact R221.endpoints_ok) (sorted_of_strict _ R221.strict)

theorem row222 : RowHistogram (V2K14MovingAffine01.part11[6]) := by
  let r := V2K14MovingAffine01.part11[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R222.groups R222.strict
  · rw [show r.sourceIndex = 253 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R222.tape R222.word (explicit_masks _) R222.groups
      R222.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R222.weights by decide +kernel]
        exact R222.endpoints_ok) (sorted_of_strict _ R222.strict)

theorem row223 : RowHistogram (V2K14MovingAffine01.part11[7]) := by
  let r := V2K14MovingAffine01.part11[7]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R223.groups R223.strict
  · rw [show r.sourceIndex = 254 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R223.tape R223.word (explicit_masks _) R223.groups
      R223.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R223.weights by decide +kernel]
        exact R223.endpoints_ok) (sorted_of_strict _ R223.strict)

theorem V2K14GroupRows027_covered : ∀ r ∈ V2K14MovingAffine01.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row216
  · exact row217
  · exact row218
  · exact row219
  · exact row220
  · exact row221
  · exact row222
  · exact row223

end DistinctCycleLengths.V2K14Moving.GroupChecks
