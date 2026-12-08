module
public import DistinctCycleLengths.V2K14MovingAffine00
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0024
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0025
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0026
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0027
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0028
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0029
public import DistinctCycleLengths.V2K14GroupEvidence0030
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0031

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row24 : RowHistogram (V2K14MovingAffine00.part3[0]) := by
  let r := V2K14MovingAffine00.part3[0]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R24.groups R24.strict
  · rw [show r.sourceIndex = 31 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R24.tape R24.word (explicit_masks _) R24.groups
      R24.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R24.weights by decide +kernel]
        exact R24.endpoints_ok) (sorted_of_strict _ R24.strict)

theorem row25 : RowHistogram (V2K14MovingAffine00.part3[1]) := by
  let r := V2K14MovingAffine00.part3[1]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R25.groups R25.strict
  · rw [show r.sourceIndex = 32 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R25.tape R25.word (explicit_masks _) R25.groups
      R25.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R25.weights by decide +kernel]
        exact R25.endpoints_ok) (sorted_of_strict _ R25.strict)

theorem row26 : RowHistogram (V2K14MovingAffine00.part3[2]) := by
  let r := V2K14MovingAffine00.part3[2]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R26.groups R26.strict
  · rw [show r.sourceIndex = 33 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R26.tape R26.word (explicit_masks _) R26.groups
      R26.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R26.weights by decide +kernel]
        exact R26.endpoints_ok) (sorted_of_strict _ R26.strict)

theorem row27 : RowHistogram (V2K14MovingAffine00.part3[3]) := by
  let r := V2K14MovingAffine00.part3[3]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R27.groups R27.strict
  · rw [show r.sourceIndex = 34 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R27.tape R27.word (explicit_masks _) R27.groups
      R27.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R27.weights by decide +kernel]
        exact R27.endpoints_ok) (sorted_of_strict _ R27.strict)

theorem row28 : RowHistogram (V2K14MovingAffine00.part3[4]) := by
  let r := V2K14MovingAffine00.part3[4]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R28.groups R28.strict
  · rw [show r.sourceIndex = 35 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R28.tape R28.word (explicit_masks _) R28.groups
      R28.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R28.weights by decide +kernel]
        exact R28.endpoints_ok) (sorted_of_strict _ R28.strict)

theorem row29 : RowHistogram (V2K14MovingAffine00.part3[5]) := by
  let r := V2K14MovingAffine00.part3[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R29.groups R29.strict
  · rw [show r.sourceIndex = 36 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R29.tape R29.word (explicit_masks _) R29.groups
      R29.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R29.weights by decide +kernel]
        exact R29.endpoints_ok) (sorted_of_strict _ R29.strict)

theorem row30 : RowHistogram (V2K14MovingAffine00.part3[6]) := by
  let r := V2K14MovingAffine00.part3[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R30.groups R30.strict
  · rw [show r.sourceIndex = 37 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R30.tape R30.word (explicit_masks _) R30.groups
      R30.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R30.weights by decide +kernel]
        exact R30.endpoints_ok) (sorted_of_strict _ R30.strict)

theorem row31 : RowHistogram (V2K14MovingAffine00.part3[7]) := by
  let r := V2K14MovingAffine00.part3[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R31.groups R31.strict
  · rw [show r.sourceIndex = 38 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R31.tape R31.word (explicit_masks _) R31.groups
      R31.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R31.weights by decide +kernel]
        exact R31.endpoints_ok) (sorted_of_strict _ R31.strict)

theorem V2K14GroupRows003_covered : ∀ r ∈ V2K14MovingAffine00.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31

end DistinctCycleLengths.V2K14Moving.GroupChecks
