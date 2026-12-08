module
public import DistinctCycleLengths.V2K14MovingAffine00
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0056
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0057
public import DistinctCycleLengths.V2K14GroupEvidence0058
public import DistinctCycleLengths.V2K14GroupEvidence0059
public import DistinctCycleLengths.V2K14GroupEvidence0060
public import DistinctCycleLengths.V2K14GroupEvidence0061
public import DistinctCycleLengths.V2K14GroupEvidence0062
public import DistinctCycleLengths.V2K14GroupEvidence0063

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row56 : RowHistogram (V2K14MovingAffine00.part7[0]) := by
  let r := V2K14MovingAffine00.part7[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R56.groups R56.strict
  · rw [show r.sourceIndex = 71 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R56.tape R56.word (explicit_masks _) R56.groups
      R56.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R56.weights by decide +kernel]
        exact R56.endpoints_ok) (sorted_of_strict _ R56.strict)

theorem row57 : RowHistogram (V2K14MovingAffine00.part7[1]) := by
  let r := V2K14MovingAffine00.part7[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R57.groups R57.strict
  · rw [show r.sourceIndex = 72 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R57.tape R57.word (explicit_masks _) R57.groups
      R57.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R57.weights by decide +kernel]
        exact R57.endpoints_ok) (sorted_of_strict _ R57.strict)

theorem row58 : RowHistogram (V2K14MovingAffine00.part7[2]) := by
  let r := V2K14MovingAffine00.part7[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R58.groups R58.strict
  · rw [show r.sourceIndex = 73 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R58.tape R58.word (explicit_masks _) R58.groups
      R58.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R58.weights by decide +kernel]
        exact R58.endpoints_ok) (sorted_of_strict _ R58.strict)

theorem row59 : RowHistogram (V2K14MovingAffine00.part7[3]) := by
  let r := V2K14MovingAffine00.part7[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R59.groups R59.strict
  · rw [show r.sourceIndex = 74 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R59.tape R59.word (explicit_masks _) R59.groups
      R59.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R59.weights by decide +kernel]
        exact R59.endpoints_ok) (sorted_of_strict _ R59.strict)

theorem row60 : RowHistogram (V2K14MovingAffine00.part7[4]) := by
  let r := V2K14MovingAffine00.part7[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R60.groups R60.strict
  · rw [show r.sourceIndex = 75 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R60.tape R60.word (explicit_masks _) R60.groups
      R60.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R60.weights by decide +kernel]
        exact R60.endpoints_ok) (sorted_of_strict _ R60.strict)

theorem row61 : RowHistogram (V2K14MovingAffine00.part7[5]) := by
  let r := V2K14MovingAffine00.part7[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R61.groups R61.strict
  · rw [show r.sourceIndex = 76 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R61.tape R61.word (explicit_masks _) R61.groups
      R61.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R61.weights by decide +kernel]
        exact R61.endpoints_ok) (sorted_of_strict _ R61.strict)

theorem row62 : RowHistogram (V2K14MovingAffine00.part7[6]) := by
  let r := V2K14MovingAffine00.part7[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R62.groups R62.strict
  · rw [show r.sourceIndex = 77 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R62.tape R62.word (explicit_masks _) R62.groups
      R62.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R62.weights by decide +kernel]
        exact R62.endpoints_ok) (sorted_of_strict _ R62.strict)

theorem row63 : RowHistogram (V2K14MovingAffine00.part7[7]) := by
  let r := V2K14MovingAffine00.part7[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R63.groups R63.strict
  · rw [show r.sourceIndex = 78 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R63.tape R63.word (explicit_masks _) R63.groups
      R63.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R63.weights by decide +kernel]
        exact R63.endpoints_ok) (sorted_of_strict _ R63.strict)

theorem V2K14GroupRows007_covered : ∀ r ∈ V2K14MovingAffine00.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63

end DistinctCycleLengths.V2K14Moving.GroupChecks
