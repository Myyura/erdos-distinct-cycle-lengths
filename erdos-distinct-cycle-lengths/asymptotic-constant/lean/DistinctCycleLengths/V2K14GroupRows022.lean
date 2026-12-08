module
public import DistinctCycleLengths.V2K14MovingAffine01
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0176
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0177
public import DistinctCycleLengths.V2K14GroupEvidence0178
public import DistinctCycleLengths.V2K14GroupEvidence0179
public import DistinctCycleLengths.V2K14GroupEvidence0180
public import DistinctCycleLengths.V2K14GroupEvidence0181
public import DistinctCycleLengths.V2K14GroupEvidence0182
public import DistinctCycleLengths.V2K14GroupEvidence0183

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row176 : RowHistogram (V2K14MovingAffine01.part6[0]) := by
  let r := V2K14MovingAffine01.part6[0]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R176.groups R176.strict
  · rw [show r.sourceIndex = 207 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R176.tape R176.word (explicit_masks _) R176.groups
      R176.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R176.weights by decide +kernel]
        exact R176.endpoints_ok) (sorted_of_strict _ R176.strict)

theorem row177 : RowHistogram (V2K14MovingAffine01.part6[1]) := by
  let r := V2K14MovingAffine01.part6[1]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R177.groups R177.strict
  · rw [show r.sourceIndex = 208 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R177.tape R177.word (explicit_masks _) R177.groups
      R177.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R177.weights by decide +kernel]
        exact R177.endpoints_ok) (sorted_of_strict _ R177.strict)

theorem row178 : RowHistogram (V2K14MovingAffine01.part6[2]) := by
  let r := V2K14MovingAffine01.part6[2]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R178.groups R178.strict
  · rw [show r.sourceIndex = 209 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R178.tape R178.word (explicit_masks _) R178.groups
      R178.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R178.weights by decide +kernel]
        exact R178.endpoints_ok) (sorted_of_strict _ R178.strict)

theorem row179 : RowHistogram (V2K14MovingAffine01.part6[3]) := by
  let r := V2K14MovingAffine01.part6[3]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R179.groups R179.strict
  · rw [show r.sourceIndex = 210 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R179.tape R179.word (explicit_masks _) R179.groups
      R179.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R179.weights by decide +kernel]
        exact R179.endpoints_ok) (sorted_of_strict _ R179.strict)

theorem row180 : RowHistogram (V2K14MovingAffine01.part6[4]) := by
  let r := V2K14MovingAffine01.part6[4]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R180.groups R180.strict
  · rw [show r.sourceIndex = 211 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R180.tape R180.word (explicit_masks _) R180.groups
      R180.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R180.weights by decide +kernel]
        exact R180.endpoints_ok) (sorted_of_strict _ R180.strict)

theorem row181 : RowHistogram (V2K14MovingAffine01.part6[5]) := by
  let r := V2K14MovingAffine01.part6[5]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R181.groups R181.strict
  · rw [show r.sourceIndex = 212 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R181.tape R181.word (explicit_masks _) R181.groups
      R181.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R181.weights by decide +kernel]
        exact R181.endpoints_ok) (sorted_of_strict _ R181.strict)

theorem row182 : RowHistogram (V2K14MovingAffine01.part6[6]) := by
  let r := V2K14MovingAffine01.part6[6]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R182.groups R182.strict
  · rw [show r.sourceIndex = 213 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R182.tape R182.word (explicit_masks _) R182.groups
      R182.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R182.weights by decide +kernel]
        exact R182.endpoints_ok) (sorted_of_strict _ R182.strict)

theorem row183 : RowHistogram (V2K14MovingAffine01.part6[7]) := by
  let r := V2K14MovingAffine01.part6[7]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R183.groups R183.strict
  · rw [show r.sourceIndex = 214 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R183.tape R183.word (explicit_masks _) R183.groups
      R183.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R183.weights by decide +kernel]
        exact R183.endpoints_ok) (sorted_of_strict _ R183.strict)

theorem V2K14GroupRows022_covered : ∀ r ∈ V2K14MovingAffine01.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row176
  · exact row177
  · exact row178
  · exact row179
  · exact row180
  · exact row181
  · exact row182
  · exact row183

end DistinctCycleLengths.V2K14Moving.GroupChecks
