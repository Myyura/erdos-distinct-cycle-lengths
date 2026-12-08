module
public import DistinctCycleLengths.V2K14MovingAffine07
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1008
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1009
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1010
public import DistinctCycleLengths.V2K14GroupEvidence1011
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1012
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1013
public import DistinctCycleLengths.V2K14GroupEvidence1014
public import DistinctCycleLengths.V2K14GroupEvidence1015

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1008 : RowHistogram (V2K14MovingAffine07.part14[0]) := by
  let r := V2K14MovingAffine07.part14[0]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1008.groups R1008.strict
  · rw [show r.sourceIndex = 1039 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1008.tape R1008.word (explicit_masks _) R1008.groups
      R1008.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1008.weights by decide +kernel]
        exact R1008.endpoints_ok) (sorted_of_strict _ R1008.strict)

theorem row1009 : RowHistogram (V2K14MovingAffine07.part14[1]) := by
  let r := V2K14MovingAffine07.part14[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1009.groups R1009.strict
  · rw [show r.sourceIndex = 1040 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1009.tape R1009.word (explicit_masks _) R1009.groups
      R1009.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1009.weights by decide +kernel]
        exact R1009.endpoints_ok) (sorted_of_strict _ R1009.strict)

theorem row1010 : RowHistogram (V2K14MovingAffine07.part14[2]) := by
  let r := V2K14MovingAffine07.part14[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1010.groups R1010.strict
  · rw [show r.sourceIndex = 1041 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1010.tape R1010.word (explicit_masks _) R1010.groups
      R1010.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R1010.weights by decide +kernel]
        exact R1010.endpoints_ok) (sorted_of_strict _ R1010.strict)

theorem row1011 : RowHistogram (V2K14MovingAffine07.part14[3]) := by
  let r := V2K14MovingAffine07.part14[3]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1011.groups R1011.strict
  · rw [show r.sourceIndex = 1042 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1011.tape R1011.word (explicit_masks _) R1011.groups
      R1011.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1011.weights by decide +kernel]
        exact R1011.endpoints_ok) (sorted_of_strict _ R1011.strict)

theorem row1012 : RowHistogram (V2K14MovingAffine07.part14[4]) := by
  let r := V2K14MovingAffine07.part14[4]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1012.groups R1012.strict
  · rw [show r.sourceIndex = 1043 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1012.tape R1012.word (explicit_masks _) R1012.groups
      R1012.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1012.weights by decide +kernel]
        exact R1012.endpoints_ok) (sorted_of_strict _ R1012.strict)

theorem row1013 : RowHistogram (V2K14MovingAffine07.part14[5]) := by
  let r := V2K14MovingAffine07.part14[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1013.groups R1013.strict
  · rw [show r.sourceIndex = 1044 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1013.tape R1013.word (explicit_masks _) R1013.groups
      R1013.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1013.weights by decide +kernel]
        exact R1013.endpoints_ok) (sorted_of_strict _ R1013.strict)

theorem row1014 : RowHistogram (V2K14MovingAffine07.part14[6]) := by
  let r := V2K14MovingAffine07.part14[6]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1014.groups R1014.strict
  · rw [show r.sourceIndex = 1045 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1014.tape R1014.word (explicit_masks _) R1014.groups
      R1014.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1014.weights by decide +kernel]
        exact R1014.endpoints_ok) (sorted_of_strict _ R1014.strict)

theorem row1015 : RowHistogram (V2K14MovingAffine07.part14[7]) := by
  let r := V2K14MovingAffine07.part14[7]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1015.groups R1015.strict
  · rw [show r.sourceIndex = 1046 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1015.tape R1015.word (explicit_masks _) R1015.groups
      R1015.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1015.weights by decide +kernel]
        exact R1015.endpoints_ok) (sorted_of_strict _ R1015.strict)

theorem V2K14GroupRows126_covered : ∀ r ∈ V2K14MovingAffine07.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1008
  · exact row1009
  · exact row1010
  · exact row1011
  · exact row1012
  · exact row1013
  · exact row1014
  · exact row1015

end DistinctCycleLengths.V2K14Moving.GroupChecks
