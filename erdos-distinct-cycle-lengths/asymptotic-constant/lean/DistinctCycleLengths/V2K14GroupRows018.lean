module
public import DistinctCycleLengths.V2K14MovingAffine01
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0144
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0145
public import DistinctCycleLengths.V2K14GroupEvidence0146
public import DistinctCycleLengths.V2K14GroupEvidence0147
public import DistinctCycleLengths.V2K14GroupEvidence0148
public import DistinctCycleLengths.V2K14GroupEvidence0149
public import DistinctCycleLengths.V2K14GroupEvidence0150
public import DistinctCycleLengths.V2K14GroupEvidence0151

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row144 : RowHistogram (V2K14MovingAffine01.part2[0]) := by
  let r := V2K14MovingAffine01.part2[0]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R144.groups R144.strict
  · rw [show r.sourceIndex = 175 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R144.tape R144.word (explicit_masks _) R144.groups
      R144.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R144.weights by decide +kernel]
        exact R144.endpoints_ok) (sorted_of_strict _ R144.strict)

theorem row145 : RowHistogram (V2K14MovingAffine01.part2[1]) := by
  let r := V2K14MovingAffine01.part2[1]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R145.groups R145.strict
  · rw [show r.sourceIndex = 176 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R145.tape R145.word (explicit_masks _) R145.groups
      R145.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R145.weights by decide +kernel]
        exact R145.endpoints_ok) (sorted_of_strict _ R145.strict)

theorem row146 : RowHistogram (V2K14MovingAffine01.part2[2]) := by
  let r := V2K14MovingAffine01.part2[2]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R146.groups R146.strict
  · rw [show r.sourceIndex = 177 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R146.tape R146.word (explicit_masks _) R146.groups
      R146.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R146.weights by decide +kernel]
        exact R146.endpoints_ok) (sorted_of_strict _ R146.strict)

theorem row147 : RowHistogram (V2K14MovingAffine01.part2[3]) := by
  let r := V2K14MovingAffine01.part2[3]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R147.groups R147.strict
  · rw [show r.sourceIndex = 178 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R147.tape R147.word (explicit_masks _) R147.groups
      R147.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R147.weights by decide +kernel]
        exact R147.endpoints_ok) (sorted_of_strict _ R147.strict)

theorem row148 : RowHistogram (V2K14MovingAffine01.part2[4]) := by
  let r := V2K14MovingAffine01.part2[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R148.groups R148.strict
  · rw [show r.sourceIndex = 179 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R148.tape R148.word (explicit_masks _) R148.groups
      R148.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R148.weights by decide +kernel]
        exact R148.endpoints_ok) (sorted_of_strict _ R148.strict)

theorem row149 : RowHistogram (V2K14MovingAffine01.part2[5]) := by
  let r := V2K14MovingAffine01.part2[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R149.groups R149.strict
  · rw [show r.sourceIndex = 180 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R149.tape R149.word (explicit_masks _) R149.groups
      R149.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R149.weights by decide +kernel]
        exact R149.endpoints_ok) (sorted_of_strict _ R149.strict)

theorem row150 : RowHistogram (V2K14MovingAffine01.part2[6]) := by
  let r := V2K14MovingAffine01.part2[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R150.groups R150.strict
  · rw [show r.sourceIndex = 181 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R150.tape R150.word (explicit_masks _) R150.groups
      R150.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R150.weights by decide +kernel]
        exact R150.endpoints_ok) (sorted_of_strict _ R150.strict)

theorem row151 : RowHistogram (V2K14MovingAffine01.part2[7]) := by
  let r := V2K14MovingAffine01.part2[7]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R151.groups R151.strict
  · rw [show r.sourceIndex = 182 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R151.tape R151.word (explicit_masks _) R151.groups
      R151.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R151.weights by decide +kernel]
        exact R151.endpoints_ok) (sorted_of_strict _ R151.strict)

theorem V2K14GroupRows018_covered : ∀ r ∈ V2K14MovingAffine01.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row144
  · exact row145
  · exact row146
  · exact row147
  · exact row148
  · exact row149
  · exact row150
  · exact row151

end DistinctCycleLengths.V2K14Moving.GroupChecks
