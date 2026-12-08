module
public import DistinctCycleLengths.V2K14MovingAffine01
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0168
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0169
public import DistinctCycleLengths.V2K14GroupEvidence0170
public import DistinctCycleLengths.V2K14GroupEvidence0171
public import DistinctCycleLengths.V2K14GroupEvidence0172
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0173
public import DistinctCycleLengths.V2K14GroupEvidence0174
public import DistinctCycleLengths.V2K14GroupEvidence0175

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row168 : RowHistogram (V2K14MovingAffine01.part5[0]) := by
  let r := V2K14MovingAffine01.part5[0]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R168.groups R168.strict
  · rw [show r.sourceIndex = 199 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R168.tape R168.word (explicit_masks _) R168.groups
      R168.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R168.weights by decide +kernel]
        exact R168.endpoints_ok) (sorted_of_strict _ R168.strict)

theorem row169 : RowHistogram (V2K14MovingAffine01.part5[1]) := by
  let r := V2K14MovingAffine01.part5[1]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R169.groups R169.strict
  · rw [show r.sourceIndex = 200 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R169.tape R169.word (explicit_masks _) R169.groups
      R169.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R169.weights by decide +kernel]
        exact R169.endpoints_ok) (sorted_of_strict _ R169.strict)

theorem row170 : RowHistogram (V2K14MovingAffine01.part5[2]) := by
  let r := V2K14MovingAffine01.part5[2]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R170.groups R170.strict
  · rw [show r.sourceIndex = 201 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R170.tape R170.word (explicit_masks _) R170.groups
      R170.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R170.weights by decide +kernel]
        exact R170.endpoints_ok) (sorted_of_strict _ R170.strict)

theorem row171 : RowHistogram (V2K14MovingAffine01.part5[3]) := by
  let r := V2K14MovingAffine01.part5[3]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R171.groups R171.strict
  · rw [show r.sourceIndex = 202 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R171.tape R171.word (explicit_masks _) R171.groups
      R171.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R171.weights by decide +kernel]
        exact R171.endpoints_ok) (sorted_of_strict _ R171.strict)

theorem row172 : RowHistogram (V2K14MovingAffine01.part5[4]) := by
  let r := V2K14MovingAffine01.part5[4]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R172.groups R172.strict
  · rw [show r.sourceIndex = 203 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R172.tape R172.word (explicit_masks _) R172.groups
      R172.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R172.weights by decide +kernel]
        exact R172.endpoints_ok) (sorted_of_strict _ R172.strict)

theorem row173 : RowHistogram (V2K14MovingAffine01.part5[5]) := by
  let r := V2K14MovingAffine01.part5[5]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R173.groups R173.strict
  · rw [show r.sourceIndex = 204 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R173.tape R173.word (explicit_masks _) R173.groups
      R173.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R173.weights by decide +kernel]
        exact R173.endpoints_ok) (sorted_of_strict _ R173.strict)

theorem row174 : RowHistogram (V2K14MovingAffine01.part5[6]) := by
  let r := V2K14MovingAffine01.part5[6]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R174.groups R174.strict
  · rw [show r.sourceIndex = 205 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R174.tape R174.word (explicit_masks _) R174.groups
      R174.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R174.weights by decide +kernel]
        exact R174.endpoints_ok) (sorted_of_strict _ R174.strict)

theorem row175 : RowHistogram (V2K14MovingAffine01.part5[7]) := by
  let r := V2K14MovingAffine01.part5[7]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R175.groups R175.strict
  · rw [show r.sourceIndex = 206 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R175.tape R175.word (explicit_masks _) R175.groups
      R175.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R175.weights by decide +kernel]
        exact R175.endpoints_ok) (sorted_of_strict _ R175.strict)

theorem V2K14GroupRows021_covered : ∀ r ∈ V2K14MovingAffine01.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row168
  · exact row169
  · exact row170
  · exact row171
  · exact row172
  · exact row173
  · exact row174
  · exact row175

end DistinctCycleLengths.V2K14Moving.GroupChecks
