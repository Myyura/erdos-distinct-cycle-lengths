module
public import DistinctCycleLengths.V2K14MovingAffine08
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1024
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1025
public import DistinctCycleLengths.V2K14GroupEvidence1026
public import DistinctCycleLengths.V2K14GroupEvidence1027
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1028
public import DistinctCycleLengths.V2K14GroupEvidence1029
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1030
public import DistinctCycleLengths.V2K14GroupEvidence1031

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1024 : RowHistogram (V2K14MovingAffine08.part0[0]) := by
  let r := V2K14MovingAffine08.part0[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1024.groups R1024.strict
  · rw [show r.sourceIndex = 1055 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1024.tape R1024.word (explicit_masks _) R1024.groups
      R1024.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1024.weights by decide +kernel]
        exact R1024.endpoints_ok) (sorted_of_strict _ R1024.strict)

theorem row1025 : RowHistogram (V2K14MovingAffine08.part0[1]) := by
  let r := V2K14MovingAffine08.part0[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1025.groups R1025.strict
  · rw [show r.sourceIndex = 1056 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1025.tape R1025.word (explicit_masks _) R1025.groups
      R1025.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1025.weights by decide +kernel]
        exact R1025.endpoints_ok) (sorted_of_strict _ R1025.strict)

theorem row1026 : RowHistogram (V2K14MovingAffine08.part0[2]) := by
  let r := V2K14MovingAffine08.part0[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1026.groups R1026.strict
  · rw [show r.sourceIndex = 1057 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1026.tape R1026.word (explicit_masks _) R1026.groups
      R1026.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1026.weights by decide +kernel]
        exact R1026.endpoints_ok) (sorted_of_strict _ R1026.strict)

theorem row1027 : RowHistogram (V2K14MovingAffine08.part0[3]) := by
  let r := V2K14MovingAffine08.part0[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1027.groups R1027.strict
  · rw [show r.sourceIndex = 1058 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1027.tape R1027.word (explicit_masks _) R1027.groups
      R1027.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1027.weights by decide +kernel]
        exact R1027.endpoints_ok) (sorted_of_strict _ R1027.strict)

theorem row1028 : RowHistogram (V2K14MovingAffine08.part0[4]) := by
  let r := V2K14MovingAffine08.part0[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1028.groups R1028.strict
  · rw [show r.sourceIndex = 1059 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1028.tape R1028.word (explicit_masks _) R1028.groups
      R1028.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1028.weights by decide +kernel]
        exact R1028.endpoints_ok) (sorted_of_strict _ R1028.strict)

theorem row1029 : RowHistogram (V2K14MovingAffine08.part0[5]) := by
  let r := V2K14MovingAffine08.part0[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1029.groups R1029.strict
  · rw [show r.sourceIndex = 1060 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1029.tape R1029.word (explicit_masks _) R1029.groups
      R1029.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1029.weights by decide +kernel]
        exact R1029.endpoints_ok) (sorted_of_strict _ R1029.strict)

theorem row1030 : RowHistogram (V2K14MovingAffine08.part0[6]) := by
  let r := V2K14MovingAffine08.part0[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1030.groups R1030.strict
  · rw [show r.sourceIndex = 1061 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1030.tape R1030.word (explicit_masks _) R1030.groups
      R1030.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1030.weights by decide +kernel]
        exact R1030.endpoints_ok) (sorted_of_strict _ R1030.strict)

theorem row1031 : RowHistogram (V2K14MovingAffine08.part0[7]) := by
  let r := V2K14MovingAffine08.part0[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1031.groups R1031.strict
  · rw [show r.sourceIndex = 1062 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1031.tape R1031.word (explicit_masks _) R1031.groups
      R1031.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1031.weights by decide +kernel]
        exact R1031.endpoints_ok) (sorted_of_strict _ R1031.strict)

theorem V2K14GroupRows128_covered : ∀ r ∈ V2K14MovingAffine08.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1024
  · exact row1025
  · exact row1026
  · exact row1027
  · exact row1028
  · exact row1029
  · exact row1030
  · exact row1031

end DistinctCycleLengths.V2K14Moving.GroupChecks
