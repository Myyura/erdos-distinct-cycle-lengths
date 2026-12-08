module
public import DistinctCycleLengths.V2K14MovingAffine00
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0064
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0065
public import DistinctCycleLengths.V2K14GroupEvidence0066
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence0067
public import DistinctCycleLengths.V2K14GroupEvidence0068
public import DistinctCycleLengths.V2K14GroupEvidence0069
public import DistinctCycleLengths.V2K14Shape21
public import DistinctCycleLengths.V2K14GroupEvidence0070
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0071

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row64 : RowHistogram (V2K14MovingAffine00.part8[0]) := by
  let r := V2K14MovingAffine00.part8[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R64.groups R64.strict
  · rw [show r.sourceIndex = 79 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R64.tape R64.word (explicit_masks _) R64.groups
      R64.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R64.weights by decide +kernel]
        exact R64.endpoints_ok) (sorted_of_strict _ R64.strict)

theorem row65 : RowHistogram (V2K14MovingAffine00.part8[1]) := by
  let r := V2K14MovingAffine00.part8[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R65.groups R65.strict
  · rw [show r.sourceIndex = 80 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R65.tape R65.word (explicit_masks _) R65.groups
      R65.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R65.weights by decide +kernel]
        exact R65.endpoints_ok) (sorted_of_strict _ R65.strict)

theorem row66 : RowHistogram (V2K14MovingAffine00.part8[2]) := by
  let r := V2K14MovingAffine00.part8[2]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R66.groups R66.strict
  · rw [show r.sourceIndex = 81 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R66.tape R66.word (explicit_masks _) R66.groups
      R66.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R66.weights by decide +kernel]
        exact R66.endpoints_ok) (sorted_of_strict _ R66.strict)

theorem row67 : RowHistogram (V2K14MovingAffine00.part8[3]) := by
  let r := V2K14MovingAffine00.part8[3]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R67.groups R67.strict
  · rw [show r.sourceIndex = 82 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R67.tape R67.word (explicit_masks _) R67.groups
      R67.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R67.weights by decide +kernel]
        exact R67.endpoints_ok) (sorted_of_strict _ R67.strict)

theorem row68 : RowHistogram (V2K14MovingAffine00.part8[4]) := by
  let r := V2K14MovingAffine00.part8[4]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R68.groups R68.strict
  · rw [show r.sourceIndex = 83 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R68.tape R68.word (explicit_masks _) R68.groups
      R68.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R68.weights by decide +kernel]
        exact R68.endpoints_ok) (sorted_of_strict _ R68.strict)

theorem row69 : RowHistogram (V2K14MovingAffine00.part8[5]) := by
  let r := V2K14MovingAffine00.part8[5]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R69.groups R69.strict
  · rw [show r.sourceIndex = 84 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R69.tape R69.word (explicit_masks _) R69.groups
      R69.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R69.weights by decide +kernel]
        exact R69.endpoints_ok) (sorted_of_strict _ R69.strict)

theorem row70 : RowHistogram (V2K14MovingAffine00.part8[6]) := by
  let r := V2K14MovingAffine00.part8[6]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R70.groups R70.strict
  · rw [show r.sourceIndex = 85 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R70.tape R70.word (explicit_masks _) R70.groups
      R70.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R70.weights by decide +kernel]
        exact R70.endpoints_ok) (sorted_of_strict _ R70.strict)

theorem row71 : RowHistogram (V2K14MovingAffine00.part8[7]) := by
  let r := V2K14MovingAffine00.part8[7]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R71.groups R71.strict
  · rw [show r.sourceIndex = 86 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R71.tape R71.word (explicit_masks _) R71.groups
      R71.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R71.weights by decide +kernel]
        exact R71.endpoints_ok) (sorted_of_strict _ R71.strict)

theorem V2K14GroupRows008_covered : ∀ r ∈ V2K14MovingAffine00.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71

end DistinctCycleLengths.V2K14Moving.GroupChecks
