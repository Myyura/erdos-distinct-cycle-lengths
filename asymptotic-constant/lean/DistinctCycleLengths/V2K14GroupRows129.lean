module
public import DistinctCycleLengths.V2K14MovingAffine08
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1032
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1033
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1034
public import DistinctCycleLengths.V2K14GroupEvidence1035
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1036
public import DistinctCycleLengths.V2K14GroupEvidence1037
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1038
public import DistinctCycleLengths.V2K14Shape16
public import DistinctCycleLengths.V2K14GroupEvidence1039

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1032 : RowHistogram (V2K14MovingAffine08.part1[0]) := by
  let r := V2K14MovingAffine08.part1[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1032.groups R1032.strict
  · rw [show r.sourceIndex = 1063 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1032.tape R1032.word (explicit_masks _) R1032.groups
      R1032.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1032.weights by decide +kernel]
        exact R1032.endpoints_ok) (sorted_of_strict _ R1032.strict)

theorem row1033 : RowHistogram (V2K14MovingAffine08.part1[1]) := by
  let r := V2K14MovingAffine08.part1[1]
  let s := Spectra.shape118
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1033.groups R1033.strict
  · rw [show r.sourceIndex = 1064 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1033.tape R1033.word (explicit_masks _) R1033.groups
      R1033.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1033.weights by decide +kernel]
        exact R1033.endpoints_ok) (sorted_of_strict _ R1033.strict)

theorem row1034 : RowHistogram (V2K14MovingAffine08.part1[2]) := by
  let r := V2K14MovingAffine08.part1[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1034.groups R1034.strict
  · rw [show r.sourceIndex = 1065 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1034.tape R1034.word (explicit_masks _) R1034.groups
      R1034.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1034.weights by decide +kernel]
        exact R1034.endpoints_ok) (sorted_of_strict _ R1034.strict)

theorem row1035 : RowHistogram (V2K14MovingAffine08.part1[3]) := by
  let r := V2K14MovingAffine08.part1[3]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1035.groups R1035.strict
  · rw [show r.sourceIndex = 1066 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1035.tape R1035.word (explicit_masks _) R1035.groups
      R1035.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1035.weights by decide +kernel]
        exact R1035.endpoints_ok) (sorted_of_strict _ R1035.strict)

theorem row1036 : RowHistogram (V2K14MovingAffine08.part1[4]) := by
  let r := V2K14MovingAffine08.part1[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1036.groups R1036.strict
  · rw [show r.sourceIndex = 1067 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1036.tape R1036.word (explicit_masks _) R1036.groups
      R1036.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1036.weights by decide +kernel]
        exact R1036.endpoints_ok) (sorted_of_strict _ R1036.strict)

theorem row1037 : RowHistogram (V2K14MovingAffine08.part1[5]) := by
  let r := V2K14MovingAffine08.part1[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1037.groups R1037.strict
  · rw [show r.sourceIndex = 1068 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1037.tape R1037.word (explicit_masks _) R1037.groups
      R1037.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1037.weights by decide +kernel]
        exact R1037.endpoints_ok) (sorted_of_strict _ R1037.strict)

theorem row1038 : RowHistogram (V2K14MovingAffine08.part1[6]) := by
  let r := V2K14MovingAffine08.part1[6]
  let s := Spectra.shape66
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1038.groups R1038.strict
  · rw [show r.sourceIndex = 1069 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1038.tape R1038.word (explicit_masks _) R1038.groups
      R1038.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1038.weights by decide +kernel]
        exact R1038.endpoints_ok) (sorted_of_strict _ R1038.strict)

theorem row1039 : RowHistogram (V2K14MovingAffine08.part1[7]) := by
  let r := V2K14MovingAffine08.part1[7]
  let s := Spectra.shape66
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1039.groups R1039.strict
  · rw [show r.sourceIndex = 1070 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1039.tape R1039.word (explicit_masks _) R1039.groups
      R1039.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1039.weights by decide +kernel]
        exact R1039.endpoints_ok) (sorted_of_strict _ R1039.strict)

theorem V2K14GroupRows129_covered : ∀ r ∈ V2K14MovingAffine08.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1032
  · exact row1033
  · exact row1034
  · exact row1035
  · exact row1036
  · exact row1037
  · exact row1038
  · exact row1039

end DistinctCycleLengths.V2K14Moving.GroupChecks
