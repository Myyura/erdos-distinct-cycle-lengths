module
public import DistinctCycleLengths.V2K14MovingAffine07
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1000
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1001
public import DistinctCycleLengths.V2K14GroupEvidence1002
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1003
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1004
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1005
public import DistinctCycleLengths.V2K14GroupEvidence1006
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1007
public import DistinctCycleLengths.V2K14Shape34

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1000 : RowHistogram (V2K14MovingAffine07.part13[0]) := by
  let r := V2K14MovingAffine07.part13[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1000.groups R1000.strict
  · rw [show r.sourceIndex = 1031 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1000.tape R1000.word (explicit_masks _) R1000.groups
      R1000.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1000.weights by decide +kernel]
        exact R1000.endpoints_ok) (sorted_of_strict _ R1000.strict)

theorem row1001 : RowHistogram (V2K14MovingAffine07.part13[1]) := by
  let r := V2K14MovingAffine07.part13[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1001.groups R1001.strict
  · rw [show r.sourceIndex = 1032 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1001.tape R1001.word (explicit_masks _) R1001.groups
      R1001.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1001.weights by decide +kernel]
        exact R1001.endpoints_ok) (sorted_of_strict _ R1001.strict)

theorem row1002 : RowHistogram (V2K14MovingAffine07.part13[2]) := by
  let r := V2K14MovingAffine07.part13[2]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1002.groups R1002.strict
  · rw [show r.sourceIndex = 1033 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1002.tape R1002.word (explicit_masks _) R1002.groups
      R1002.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1002.weights by decide +kernel]
        exact R1002.endpoints_ok) (sorted_of_strict _ R1002.strict)

theorem row1003 : RowHistogram (V2K14MovingAffine07.part13[3]) := by
  let r := V2K14MovingAffine07.part13[3]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1003.groups R1003.strict
  · rw [show r.sourceIndex = 1034 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1003.tape R1003.word (explicit_masks _) R1003.groups
      R1003.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1003.weights by decide +kernel]
        exact R1003.endpoints_ok) (sorted_of_strict _ R1003.strict)

theorem row1004 : RowHistogram (V2K14MovingAffine07.part13[4]) := by
  let r := V2K14MovingAffine07.part13[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1004.groups R1004.strict
  · rw [show r.sourceIndex = 1035 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1004.tape R1004.word (explicit_masks _) R1004.groups
      R1004.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1004.weights by decide +kernel]
        exact R1004.endpoints_ok) (sorted_of_strict _ R1004.strict)

theorem row1005 : RowHistogram (V2K14MovingAffine07.part13[5]) := by
  let r := V2K14MovingAffine07.part13[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1005.groups R1005.strict
  · rw [show r.sourceIndex = 1036 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1005.tape R1005.word (explicit_masks _) R1005.groups
      R1005.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1005.weights by decide +kernel]
        exact R1005.endpoints_ok) (sorted_of_strict _ R1005.strict)

theorem row1006 : RowHistogram (V2K14MovingAffine07.part13[6]) := by
  let r := V2K14MovingAffine07.part13[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1006.groups R1006.strict
  · rw [show r.sourceIndex = 1037 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1006.tape R1006.word (explicit_masks _) R1006.groups
      R1006.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1006.weights by decide +kernel]
        exact R1006.endpoints_ok) (sorted_of_strict _ R1006.strict)

theorem row1007 : RowHistogram (V2K14MovingAffine07.part13[7]) := by
  let r := V2K14MovingAffine07.part13[7]
  let s := Spectra.shape137
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1007.groups R1007.strict
  · rw [show r.sourceIndex = 1038 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R1007.tape R1007.word (explicit_masks _) R1007.groups
      R1007.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1007.weights by decide +kernel]
        exact R1007.endpoints_ok) (sorted_of_strict _ R1007.strict)

theorem V2K14GroupRows125_covered : ∀ r ∈ V2K14MovingAffine07.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1000
  · exact row1001
  · exact row1002
  · exact row1003
  · exact row1004
  · exact row1005
  · exact row1006
  · exact row1007

end DistinctCycleLengths.V2K14Moving.GroupChecks
