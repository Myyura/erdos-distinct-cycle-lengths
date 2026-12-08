module
public import DistinctCycleLengths.V2K14MovingAffine01
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0224
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0225
public import DistinctCycleLengths.V2K14GroupEvidence0226
public import DistinctCycleLengths.V2K14GroupEvidence0227
public import DistinctCycleLengths.V2K14GroupEvidence0228
public import DistinctCycleLengths.V2K14GroupEvidence0229
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0230
public import DistinctCycleLengths.V2K14GroupEvidence0231

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row224 : RowHistogram (V2K14MovingAffine01.part12[0]) := by
  let r := V2K14MovingAffine01.part12[0]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R224.groups R224.strict
  · rw [show r.sourceIndex = 255 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R224.tape R224.word (explicit_masks _) R224.groups
      R224.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R224.weights by decide +kernel]
        exact R224.endpoints_ok) (sorted_of_strict _ R224.strict)

theorem row225 : RowHistogram (V2K14MovingAffine01.part12[1]) := by
  let r := V2K14MovingAffine01.part12[1]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R225.groups R225.strict
  · rw [show r.sourceIndex = 256 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R225.tape R225.word (explicit_masks _) R225.groups
      R225.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R225.weights by decide +kernel]
        exact R225.endpoints_ok) (sorted_of_strict _ R225.strict)

theorem row226 : RowHistogram (V2K14MovingAffine01.part12[2]) := by
  let r := V2K14MovingAffine01.part12[2]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R226.groups R226.strict
  · rw [show r.sourceIndex = 257 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R226.tape R226.word (explicit_masks _) R226.groups
      R226.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R226.weights by decide +kernel]
        exact R226.endpoints_ok) (sorted_of_strict _ R226.strict)

theorem row227 : RowHistogram (V2K14MovingAffine01.part12[3]) := by
  let r := V2K14MovingAffine01.part12[3]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R227.groups R227.strict
  · rw [show r.sourceIndex = 258 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R227.tape R227.word (explicit_masks _) R227.groups
      R227.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R227.weights by decide +kernel]
        exact R227.endpoints_ok) (sorted_of_strict _ R227.strict)

theorem row228 : RowHistogram (V2K14MovingAffine01.part12[4]) := by
  let r := V2K14MovingAffine01.part12[4]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R228.groups R228.strict
  · rw [show r.sourceIndex = 259 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R228.tape R228.word (explicit_masks _) R228.groups
      R228.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R228.weights by decide +kernel]
        exact R228.endpoints_ok) (sorted_of_strict _ R228.strict)

theorem row229 : RowHistogram (V2K14MovingAffine01.part12[5]) := by
  let r := V2K14MovingAffine01.part12[5]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R229.groups R229.strict
  · rw [show r.sourceIndex = 260 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R229.tape R229.word (explicit_masks _) R229.groups
      R229.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R229.weights by decide +kernel]
        exact R229.endpoints_ok) (sorted_of_strict _ R229.strict)

theorem row230 : RowHistogram (V2K14MovingAffine01.part12[6]) := by
  let r := V2K14MovingAffine01.part12[6]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R230.groups R230.strict
  · rw [show r.sourceIndex = 261 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R230.tape R230.word (explicit_masks _) R230.groups
      R230.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R230.weights by decide +kernel]
        exact R230.endpoints_ok) (sorted_of_strict _ R230.strict)

theorem row231 : RowHistogram (V2K14MovingAffine01.part12[7]) := by
  let r := V2K14MovingAffine01.part12[7]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R231.groups R231.strict
  · rw [show r.sourceIndex = 262 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R231.tape R231.word (explicit_masks _) R231.groups
      R231.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R231.weights by decide +kernel]
        exact R231.endpoints_ok) (sorted_of_strict _ R231.strict)

theorem V2K14GroupRows028_covered : ∀ r ∈ V2K14MovingAffine01.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row224
  · exact row225
  · exact row226
  · exact row227
  · exact row228
  · exact row229
  · exact row230
  · exact row231

end DistinctCycleLengths.V2K14Moving.GroupChecks
