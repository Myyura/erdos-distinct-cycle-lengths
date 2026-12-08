module
public import DistinctCycleLengths.V2K14MovingAffine00
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0040
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0041
public import DistinctCycleLengths.V2K14GroupEvidence0042
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0043
public import DistinctCycleLengths.V2K14GroupEvidence0044
public import DistinctCycleLengths.V2K14GroupEvidence0045
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0046
public import DistinctCycleLengths.V2K14GroupEvidence0047

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row40 : RowHistogram (V2K14MovingAffine00.part5[0]) := by
  let r := V2K14MovingAffine00.part5[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R40.groups R40.strict
  · rw [show r.sourceIndex = 47 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R40.tape R40.word (explicit_masks _) R40.groups
      R40.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R40.weights by decide +kernel]
        exact R40.endpoints_ok) (sorted_of_strict _ R40.strict)

theorem row41 : RowHistogram (V2K14MovingAffine00.part5[1]) := by
  let r := V2K14MovingAffine00.part5[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R41.groups R41.strict
  · rw [show r.sourceIndex = 48 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R41.tape R41.word (explicit_masks _) R41.groups
      R41.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R41.weights by decide +kernel]
        exact R41.endpoints_ok) (sorted_of_strict _ R41.strict)

theorem row42 : RowHistogram (V2K14MovingAffine00.part5[2]) := by
  let r := V2K14MovingAffine00.part5[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R42.groups R42.strict
  · rw [show r.sourceIndex = 49 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R42.tape R42.word (explicit_masks _) R42.groups
      R42.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R42.weights by decide +kernel]
        exact R42.endpoints_ok) (sorted_of_strict _ R42.strict)

theorem row43 : RowHistogram (V2K14MovingAffine00.part5[3]) := by
  let r := V2K14MovingAffine00.part5[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R43.groups R43.strict
  · rw [show r.sourceIndex = 50 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R43.tape R43.word (explicit_masks _) R43.groups
      R43.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R43.weights by decide +kernel]
        exact R43.endpoints_ok) (sorted_of_strict _ R43.strict)

theorem row44 : RowHistogram (V2K14MovingAffine00.part5[4]) := by
  let r := V2K14MovingAffine00.part5[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R44.groups R44.strict
  · rw [show r.sourceIndex = 51 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R44.tape R44.word (explicit_masks _) R44.groups
      R44.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R44.weights by decide +kernel]
        exact R44.endpoints_ok) (sorted_of_strict _ R44.strict)

theorem row45 : RowHistogram (V2K14MovingAffine00.part5[5]) := by
  let r := V2K14MovingAffine00.part5[5]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R45.groups R45.strict
  · rw [show r.sourceIndex = 52 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R45.tape R45.word (explicit_masks _) R45.groups
      R45.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R45.weights by decide +kernel]
        exact R45.endpoints_ok) (sorted_of_strict _ R45.strict)

theorem row46 : RowHistogram (V2K14MovingAffine00.part5[6]) := by
  let r := V2K14MovingAffine00.part5[6]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R46.groups R46.strict
  · rw [show r.sourceIndex = 53 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R46.tape R46.word (explicit_masks _) R46.groups
      R46.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R46.weights by decide +kernel]
        exact R46.endpoints_ok) (sorted_of_strict _ R46.strict)

theorem row47 : RowHistogram (V2K14MovingAffine00.part5[7]) := by
  let r := V2K14MovingAffine00.part5[7]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R47.groups R47.strict
  · rw [show r.sourceIndex = 55 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R47.tape R47.word (explicit_masks _) R47.groups
      R47.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R47.weights by decide +kernel]
        exact R47.endpoints_ok) (sorted_of_strict _ R47.strict)

theorem V2K14GroupRows005_covered : ∀ r ∈ V2K14MovingAffine00.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47

end DistinctCycleLengths.V2K14Moving.GroupChecks
