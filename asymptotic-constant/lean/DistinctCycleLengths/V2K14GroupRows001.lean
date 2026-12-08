module
public import DistinctCycleLengths.V2K14MovingAffine00
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0008
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0009
public import DistinctCycleLengths.V2K14GroupEvidence0010
public import DistinctCycleLengths.V2K14GroupEvidence0011
public import DistinctCycleLengths.V2K14GroupEvidence0012
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0013
public import DistinctCycleLengths.V2K14GroupEvidence0014
public import DistinctCycleLengths.V2K14GroupEvidence0015

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row8 : RowHistogram (V2K14MovingAffine00.part1[0]) := by
  let r := V2K14MovingAffine00.part1[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R8.groups R8.strict
  · rw [show r.sourceIndex = 13 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R8.tape R8.word (explicit_masks _) R8.groups
      R8.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R8.weights by decide +kernel]
        exact R8.endpoints_ok) (sorted_of_strict _ R8.strict)

theorem row9 : RowHistogram (V2K14MovingAffine00.part1[1]) := by
  let r := V2K14MovingAffine00.part1[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R9.groups R9.strict
  · rw [show r.sourceIndex = 14 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R9.tape R9.word (explicit_masks _) R9.groups
      R9.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R9.weights by decide +kernel]
        exact R9.endpoints_ok) (sorted_of_strict _ R9.strict)

theorem row10 : RowHistogram (V2K14MovingAffine00.part1[2]) := by
  let r := V2K14MovingAffine00.part1[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R10.groups R10.strict
  · rw [show r.sourceIndex = 15 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R10.tape R10.word (explicit_masks _) R10.groups
      R10.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R10.weights by decide +kernel]
        exact R10.endpoints_ok) (sorted_of_strict _ R10.strict)

theorem row11 : RowHistogram (V2K14MovingAffine00.part1[3]) := by
  let r := V2K14MovingAffine00.part1[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R11.groups R11.strict
  · rw [show r.sourceIndex = 16 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R11.tape R11.word (explicit_masks _) R11.groups
      R11.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R11.weights by decide +kernel]
        exact R11.endpoints_ok) (sorted_of_strict _ R11.strict)

theorem row12 : RowHistogram (V2K14MovingAffine00.part1[4]) := by
  let r := V2K14MovingAffine00.part1[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R12.groups R12.strict
  · rw [show r.sourceIndex = 19 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R12.tape R12.word (explicit_masks _) R12.groups
      R12.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R12.weights by decide +kernel]
        exact R12.endpoints_ok) (sorted_of_strict _ R12.strict)

theorem row13 : RowHistogram (V2K14MovingAffine00.part1[5]) := by
  let r := V2K14MovingAffine00.part1[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R13.groups R13.strict
  · rw [show r.sourceIndex = 20 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R13.tape R13.word (explicit_masks _) R13.groups
      R13.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R13.weights by decide +kernel]
        exact R13.endpoints_ok) (sorted_of_strict _ R13.strict)

theorem row14 : RowHistogram (V2K14MovingAffine00.part1[6]) := by
  let r := V2K14MovingAffine00.part1[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R14.groups R14.strict
  · rw [show r.sourceIndex = 21 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R14.tape R14.word (explicit_masks _) R14.groups
      R14.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R14.weights by decide +kernel]
        exact R14.endpoints_ok) (sorted_of_strict _ R14.strict)

theorem row15 : RowHistogram (V2K14MovingAffine00.part1[7]) := by
  let r := V2K14MovingAffine00.part1[7]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R15.groups R15.strict
  · rw [show r.sourceIndex = 22 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R15.tape R15.word (explicit_masks _) R15.groups
      R15.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R15.weights by decide +kernel]
        exact R15.endpoints_ok) (sorted_of_strict _ R15.strict)

theorem V2K14GroupRows001_covered : ∀ r ∈ V2K14MovingAffine00.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15

end DistinctCycleLengths.V2K14Moving.GroupChecks
