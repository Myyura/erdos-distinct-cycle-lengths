module
public import DistinctCycleLengths.V2K14MovingAffine07
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0984
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0985
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0986
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence0987
public import DistinctCycleLengths.V2K14GroupEvidence0988
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0989
public import DistinctCycleLengths.V2K14GroupEvidence0990
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0991

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row984 : RowHistogram (V2K14MovingAffine07.part11[0]) := by
  let r := V2K14MovingAffine07.part11[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R984.groups R984.strict
  · rw [show r.sourceIndex = 1015 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R984.tape R984.word (explicit_masks _) R984.groups
      R984.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R984.weights by decide +kernel]
        exact R984.endpoints_ok) (sorted_of_strict _ R984.strict)

theorem row985 : RowHistogram (V2K14MovingAffine07.part11[1]) := by
  let r := V2K14MovingAffine07.part11[1]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R985.groups R985.strict
  · rw [show r.sourceIndex = 1016 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R985.tape R985.word (explicit_masks _) R985.groups
      R985.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R985.weights by decide +kernel]
        exact R985.endpoints_ok) (sorted_of_strict _ R985.strict)

theorem row986 : RowHistogram (V2K14MovingAffine07.part11[2]) := by
  let r := V2K14MovingAffine07.part11[2]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R986.groups R986.strict
  · rw [show r.sourceIndex = 1017 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R986.tape R986.word (explicit_masks _) R986.groups
      R986.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R986.weights by decide +kernel]
        exact R986.endpoints_ok) (sorted_of_strict _ R986.strict)

theorem row987 : RowHistogram (V2K14MovingAffine07.part11[3]) := by
  let r := V2K14MovingAffine07.part11[3]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R987.groups R987.strict
  · rw [show r.sourceIndex = 1018 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R987.tape R987.word (explicit_masks _) R987.groups
      R987.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R987.weights by decide +kernel]
        exact R987.endpoints_ok) (sorted_of_strict _ R987.strict)

theorem row988 : RowHistogram (V2K14MovingAffine07.part11[4]) := by
  let r := V2K14MovingAffine07.part11[4]
  let s := Spectra.shape18
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R988.groups R988.strict
  · rw [show r.sourceIndex = 1019 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R988.tape R988.word (explicit_masks _) R988.groups
      R988.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R988.weights by decide +kernel]
        exact R988.endpoints_ok) (sorted_of_strict _ R988.strict)

theorem row989 : RowHistogram (V2K14MovingAffine07.part11[5]) := by
  let r := V2K14MovingAffine07.part11[5]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R989.groups R989.strict
  · rw [show r.sourceIndex = 1020 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R989.tape R989.word (explicit_masks _) R989.groups
      R989.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R989.weights by decide +kernel]
        exact R989.endpoints_ok) (sorted_of_strict _ R989.strict)

theorem row990 : RowHistogram (V2K14MovingAffine07.part11[6]) := by
  let r := V2K14MovingAffine07.part11[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R990.groups R990.strict
  · rw [show r.sourceIndex = 1021 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R990.tape R990.word (explicit_masks _) R990.groups
      R990.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R990.weights by decide +kernel]
        exact R990.endpoints_ok) (sorted_of_strict _ R990.strict)

theorem row991 : RowHistogram (V2K14MovingAffine07.part11[7]) := by
  let r := V2K14MovingAffine07.part11[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R991.groups R991.strict
  · rw [show r.sourceIndex = 1022 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R991.tape R991.word (explicit_masks _) R991.groups
      R991.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R991.weights by decide +kernel]
        exact R991.endpoints_ok) (sorted_of_strict _ R991.strict)

theorem V2K14GroupRows123_covered : ∀ r ∈ V2K14MovingAffine07.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row984
  · exact row985
  · exact row986
  · exact row987
  · exact row988
  · exact row989
  · exact row990
  · exact row991

end DistinctCycleLengths.V2K14Moving.GroupChecks
