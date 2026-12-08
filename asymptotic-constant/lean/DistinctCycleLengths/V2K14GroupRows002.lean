module
public import DistinctCycleLengths.V2K14MovingAffine00
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0016
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0017
public import DistinctCycleLengths.V2K14GroupEvidence0018
public import DistinctCycleLengths.V2K14GroupEvidence0019
public import DistinctCycleLengths.V2K14GroupEvidence0020
public import DistinctCycleLengths.V2K14GroupEvidence0021
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0022
public import DistinctCycleLengths.V2K14GroupEvidence0023

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row16 : RowHistogram (V2K14MovingAffine00.part2[0]) := by
  let r := V2K14MovingAffine00.part2[0]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R16.groups R16.strict
  · rw [show r.sourceIndex = 23 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R16.tape R16.word (explicit_masks _) R16.groups
      R16.marked (by
        rw [show 320/r.edgeDen = 4 by decide +kernel, show r.weights = R16.weights by decide +kernel]
        exact R16.endpoints_ok) (sorted_of_strict _ R16.strict)

theorem row17 : RowHistogram (V2K14MovingAffine00.part2[1]) := by
  let r := V2K14MovingAffine00.part2[1]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R17.groups R17.strict
  · rw [show r.sourceIndex = 24 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R17.tape R17.word (explicit_masks _) R17.groups
      R17.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R17.weights by decide +kernel]
        exact R17.endpoints_ok) (sorted_of_strict _ R17.strict)

theorem row18 : RowHistogram (V2K14MovingAffine00.part2[2]) := by
  let r := V2K14MovingAffine00.part2[2]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R18.groups R18.strict
  · rw [show r.sourceIndex = 25 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R18.tape R18.word (explicit_masks _) R18.groups
      R18.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R18.weights by decide +kernel]
        exact R18.endpoints_ok) (sorted_of_strict _ R18.strict)

theorem row19 : RowHistogram (V2K14MovingAffine00.part2[3]) := by
  let r := V2K14MovingAffine00.part2[3]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R19.groups R19.strict
  · rw [show r.sourceIndex = 26 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R19.tape R19.word (explicit_masks _) R19.groups
      R19.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R19.weights by decide +kernel]
        exact R19.endpoints_ok) (sorted_of_strict _ R19.strict)

theorem row20 : RowHistogram (V2K14MovingAffine00.part2[4]) := by
  let r := V2K14MovingAffine00.part2[4]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R20.groups R20.strict
  · rw [show r.sourceIndex = 27 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R20.tape R20.word (explicit_masks _) R20.groups
      R20.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R20.weights by decide +kernel]
        exact R20.endpoints_ok) (sorted_of_strict _ R20.strict)

theorem row21 : RowHistogram (V2K14MovingAffine00.part2[5]) := by
  let r := V2K14MovingAffine00.part2[5]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R21.groups R21.strict
  · rw [show r.sourceIndex = 28 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R21.tape R21.word (explicit_masks _) R21.groups
      R21.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R21.weights by decide +kernel]
        exact R21.endpoints_ok) (sorted_of_strict _ R21.strict)

theorem row22 : RowHistogram (V2K14MovingAffine00.part2[6]) := by
  let r := V2K14MovingAffine00.part2[6]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R22.groups R22.strict
  · rw [show r.sourceIndex = 29 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R22.tape R22.word (explicit_masks _) R22.groups
      R22.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R22.weights by decide +kernel]
        exact R22.endpoints_ok) (sorted_of_strict _ R22.strict)

theorem row23 : RowHistogram (V2K14MovingAffine00.part2[7]) := by
  let r := V2K14MovingAffine00.part2[7]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R23.groups R23.strict
  · rw [show r.sourceIndex = 30 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R23.tape R23.word (explicit_masks _) R23.groups
      R23.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R23.weights by decide +kernel]
        exact R23.endpoints_ok) (sorted_of_strict _ R23.strict)

theorem V2K14GroupRows002_covered : ∀ r ∈ V2K14MovingAffine00.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23

end DistinctCycleLengths.V2K14Moving.GroupChecks
