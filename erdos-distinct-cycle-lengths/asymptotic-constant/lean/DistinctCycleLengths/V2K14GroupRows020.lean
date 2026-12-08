module
public import DistinctCycleLengths.V2K14MovingAffine01
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0160
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0161
public import DistinctCycleLengths.V2K14GroupEvidence0162
public import DistinctCycleLengths.V2K14GroupEvidence0163
public import DistinctCycleLengths.V2K14GroupEvidence0164
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0165
public import DistinctCycleLengths.V2K14GroupEvidence0166
public import DistinctCycleLengths.V2K14GroupEvidence0167

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row160 : RowHistogram (V2K14MovingAffine01.part4[0]) := by
  let r := V2K14MovingAffine01.part4[0]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R160.groups R160.strict
  · rw [show r.sourceIndex = 191 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R160.tape R160.word (explicit_masks _) R160.groups
      R160.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R160.weights by decide +kernel]
        exact R160.endpoints_ok) (sorted_of_strict _ R160.strict)

theorem row161 : RowHistogram (V2K14MovingAffine01.part4[1]) := by
  let r := V2K14MovingAffine01.part4[1]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R161.groups R161.strict
  · rw [show r.sourceIndex = 192 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R161.tape R161.word (explicit_masks _) R161.groups
      R161.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R161.weights by decide +kernel]
        exact R161.endpoints_ok) (sorted_of_strict _ R161.strict)

theorem row162 : RowHistogram (V2K14MovingAffine01.part4[2]) := by
  let r := V2K14MovingAffine01.part4[2]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R162.groups R162.strict
  · rw [show r.sourceIndex = 193 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R162.tape R162.word (explicit_masks _) R162.groups
      R162.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R162.weights by decide +kernel]
        exact R162.endpoints_ok) (sorted_of_strict _ R162.strict)

theorem row163 : RowHistogram (V2K14MovingAffine01.part4[3]) := by
  let r := V2K14MovingAffine01.part4[3]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R163.groups R163.strict
  · rw [show r.sourceIndex = 194 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R163.tape R163.word (explicit_masks _) R163.groups
      R163.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R163.weights by decide +kernel]
        exact R163.endpoints_ok) (sorted_of_strict _ R163.strict)

theorem row164 : RowHistogram (V2K14MovingAffine01.part4[4]) := by
  let r := V2K14MovingAffine01.part4[4]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R164.groups R164.strict
  · rw [show r.sourceIndex = 195 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R164.tape R164.word (explicit_masks _) R164.groups
      R164.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R164.weights by decide +kernel]
        exact R164.endpoints_ok) (sorted_of_strict _ R164.strict)

theorem row165 : RowHistogram (V2K14MovingAffine01.part4[5]) := by
  let r := V2K14MovingAffine01.part4[5]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R165.groups R165.strict
  · rw [show r.sourceIndex = 196 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R165.tape R165.word (explicit_masks _) R165.groups
      R165.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R165.weights by decide +kernel]
        exact R165.endpoints_ok) (sorted_of_strict _ R165.strict)

theorem row166 : RowHistogram (V2K14MovingAffine01.part4[6]) := by
  let r := V2K14MovingAffine01.part4[6]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R166.groups R166.strict
  · rw [show r.sourceIndex = 197 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R166.tape R166.word (explicit_masks _) R166.groups
      R166.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R166.weights by decide +kernel]
        exact R166.endpoints_ok) (sorted_of_strict _ R166.strict)

theorem row167 : RowHistogram (V2K14MovingAffine01.part4[7]) := by
  let r := V2K14MovingAffine01.part4[7]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R167.groups R167.strict
  · rw [show r.sourceIndex = 198 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R167.tape R167.word (explicit_masks _) R167.groups
      R167.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R167.weights by decide +kernel]
        exact R167.endpoints_ok) (sorted_of_strict _ R167.strict)

theorem V2K14GroupRows020_covered : ∀ r ∈ V2K14MovingAffine01.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row160
  · exact row161
  · exact row162
  · exact row163
  · exact row164
  · exact row165
  · exact row166
  · exact row167

end DistinctCycleLengths.V2K14Moving.GroupChecks
