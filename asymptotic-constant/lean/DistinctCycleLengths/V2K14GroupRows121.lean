module
public import DistinctCycleLengths.V2K14MovingAffine07
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0968
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0969
public import DistinctCycleLengths.V2K14GroupEvidence0970
public import DistinctCycleLengths.V2K14GroupEvidence0971
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0972
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0973
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0974
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence0975
public import DistinctCycleLengths.V2K14Shape29

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row968 : RowHistogram (V2K14MovingAffine07.part9[0]) := by
  let r := V2K14MovingAffine07.part9[0]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R968.groups R968.strict
  · rw [show r.sourceIndex = 999 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R968.tape R968.word (explicit_masks _) R968.groups
      R968.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R968.weights by decide +kernel]
        exact R968.endpoints_ok) (sorted_of_strict _ R968.strict)

theorem row969 : RowHistogram (V2K14MovingAffine07.part9[1]) := by
  let r := V2K14MovingAffine07.part9[1]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R969.groups R969.strict
  · rw [show r.sourceIndex = 1000 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R969.tape R969.word (explicit_masks _) R969.groups
      R969.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R969.weights by decide +kernel]
        exact R969.endpoints_ok) (sorted_of_strict _ R969.strict)

theorem row970 : RowHistogram (V2K14MovingAffine07.part9[2]) := by
  let r := V2K14MovingAffine07.part9[2]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R970.groups R970.strict
  · rw [show r.sourceIndex = 1001 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R970.tape R970.word (explicit_masks _) R970.groups
      R970.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R970.weights by decide +kernel]
        exact R970.endpoints_ok) (sorted_of_strict _ R970.strict)

theorem row971 : RowHistogram (V2K14MovingAffine07.part9[3]) := by
  let r := V2K14MovingAffine07.part9[3]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R971.groups R971.strict
  · rw [show r.sourceIndex = 1002 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R971.tape R971.word (explicit_masks _) R971.groups
      R971.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R971.weights by decide +kernel]
        exact R971.endpoints_ok) (sorted_of_strict _ R971.strict)

theorem row972 : RowHistogram (V2K14MovingAffine07.part9[4]) := by
  let r := V2K14MovingAffine07.part9[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R972.groups R972.strict
  · rw [show r.sourceIndex = 1003 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R972.tape R972.word (explicit_masks _) R972.groups
      R972.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R972.weights by decide +kernel]
        exact R972.endpoints_ok) (sorted_of_strict _ R972.strict)

theorem row973 : RowHistogram (V2K14MovingAffine07.part9[5]) := by
  let r := V2K14MovingAffine07.part9[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R973.groups R973.strict
  · rw [show r.sourceIndex = 1004 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R973.tape R973.word (explicit_masks _) R973.groups
      R973.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R973.weights by decide +kernel]
        exact R973.endpoints_ok) (sorted_of_strict _ R973.strict)

theorem row974 : RowHistogram (V2K14MovingAffine07.part9[6]) := by
  let r := V2K14MovingAffine07.part9[6]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R974.groups R974.strict
  · rw [show r.sourceIndex = 1005 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R974.tape R974.word (explicit_masks _) R974.groups
      R974.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R974.weights by decide +kernel]
        exact R974.endpoints_ok) (sorted_of_strict _ R974.strict)

theorem row975 : RowHistogram (V2K14MovingAffine07.part9[7]) := by
  let r := V2K14MovingAffine07.part9[7]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R975.groups R975.strict
  · rw [show r.sourceIndex = 1006 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R975.tape R975.word (explicit_masks _) R975.groups
      R975.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R975.weights by decide +kernel]
        exact R975.endpoints_ok) (sorted_of_strict _ R975.strict)

theorem V2K14GroupRows121_covered : ∀ r ∈ V2K14MovingAffine07.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row968
  · exact row969
  · exact row970
  · exact row971
  · exact row972
  · exact row973
  · exact row974
  · exact row975

end DistinctCycleLengths.V2K14Moving.GroupChecks
