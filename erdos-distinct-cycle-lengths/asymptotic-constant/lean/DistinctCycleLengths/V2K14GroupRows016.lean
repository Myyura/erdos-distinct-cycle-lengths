module
public import DistinctCycleLengths.V2K14MovingAffine01
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0128
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0129
public import DistinctCycleLengths.V2K14GroupEvidence0130
public import DistinctCycleLengths.V2K14GroupEvidence0131
public import DistinctCycleLengths.V2K14GroupEvidence0132
public import DistinctCycleLengths.V2K14GroupEvidence0133
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence0134
public import DistinctCycleLengths.V2K14GroupEvidence0135

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row128 : RowHistogram (V2K14MovingAffine01.part0[0]) := by
  let r := V2K14MovingAffine01.part0[0]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R128.groups R128.strict
  · rw [show r.sourceIndex = 159 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R128.tape R128.word (explicit_masks _) R128.groups
      R128.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R128.weights by decide +kernel]
        exact R128.endpoints_ok) (sorted_of_strict _ R128.strict)

theorem row129 : RowHistogram (V2K14MovingAffine01.part0[1]) := by
  let r := V2K14MovingAffine01.part0[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R129.groups R129.strict
  · rw [show r.sourceIndex = 160 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R129.tape R129.word (explicit_masks _) R129.groups
      R129.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R129.weights by decide +kernel]
        exact R129.endpoints_ok) (sorted_of_strict _ R129.strict)

theorem row130 : RowHistogram (V2K14MovingAffine01.part0[2]) := by
  let r := V2K14MovingAffine01.part0[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R130.groups R130.strict
  · rw [show r.sourceIndex = 161 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R130.tape R130.word (explicit_masks _) R130.groups
      R130.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R130.weights by decide +kernel]
        exact R130.endpoints_ok) (sorted_of_strict _ R130.strict)

theorem row131 : RowHistogram (V2K14MovingAffine01.part0[3]) := by
  let r := V2K14MovingAffine01.part0[3]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R131.groups R131.strict
  · rw [show r.sourceIndex = 162 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R131.tape R131.word (explicit_masks _) R131.groups
      R131.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R131.weights by decide +kernel]
        exact R131.endpoints_ok) (sorted_of_strict _ R131.strict)

theorem row132 : RowHistogram (V2K14MovingAffine01.part0[4]) := by
  let r := V2K14MovingAffine01.part0[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R132.groups R132.strict
  · rw [show r.sourceIndex = 163 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R132.tape R132.word (explicit_masks _) R132.groups
      R132.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R132.weights by decide +kernel]
        exact R132.endpoints_ok) (sorted_of_strict _ R132.strict)

theorem row133 : RowHistogram (V2K14MovingAffine01.part0[5]) := by
  let r := V2K14MovingAffine01.part0[5]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R133.groups R133.strict
  · rw [show r.sourceIndex = 164 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R133.tape R133.word (explicit_masks _) R133.groups
      R133.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R133.weights by decide +kernel]
        exact R133.endpoints_ok) (sorted_of_strict _ R133.strict)

theorem row134 : RowHistogram (V2K14MovingAffine01.part0[6]) := by
  let r := V2K14MovingAffine01.part0[6]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R134.groups R134.strict
  · rw [show r.sourceIndex = 165 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R134.tape R134.word (explicit_masks _) R134.groups
      R134.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R134.weights by decide +kernel]
        exact R134.endpoints_ok) (sorted_of_strict _ R134.strict)

theorem row135 : RowHistogram (V2K14MovingAffine01.part0[7]) := by
  let r := V2K14MovingAffine01.part0[7]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R135.groups R135.strict
  · rw [show r.sourceIndex = 166 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R135.tape R135.word (explicit_masks _) R135.groups
      R135.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R135.weights by decide +kernel]
        exact R135.endpoints_ok) (sorted_of_strict _ R135.strict)

theorem V2K14GroupRows016_covered : ∀ r ∈ V2K14MovingAffine01.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row128
  · exact row129
  · exact row130
  · exact row131
  · exact row132
  · exact row133
  · exact row134
  · exact row135

end DistinctCycleLengths.V2K14Moving.GroupChecks
