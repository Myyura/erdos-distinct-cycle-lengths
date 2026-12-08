module
public import DistinctCycleLengths.V2K14MovingAffine07
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0960
public import DistinctCycleLengths.V2K14Shape37
public import DistinctCycleLengths.V2K14GroupEvidence0961
public import DistinctCycleLengths.V2K14Shape19
public import DistinctCycleLengths.V2K14GroupEvidence0962
public import DistinctCycleLengths.V2K14Shape35
public import DistinctCycleLengths.V2K14GroupEvidence0963
public import DistinctCycleLengths.V2K14Shape38
public import DistinctCycleLengths.V2K14GroupEvidence0964
public import DistinctCycleLengths.V2K14GroupEvidence0965
public import DistinctCycleLengths.V2K14GroupEvidence0966
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence0967

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row960 : RowHistogram (V2K14MovingAffine07.part8[0]) := by
  let r := V2K14MovingAffine07.part8[0]
  let s := Spectra.shape148
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R960.groups R960.strict
  · rw [show r.sourceIndex = 991 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R960.tape R960.word (explicit_masks _) R960.groups
      R960.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R960.weights by decide +kernel]
        exact R960.endpoints_ok) (sorted_of_strict _ R960.strict)

theorem row961 : RowHistogram (V2K14MovingAffine07.part8[1]) := by
  let r := V2K14MovingAffine07.part8[1]
  let s := Spectra.shape76
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R961.groups R961.strict
  · rw [show r.sourceIndex = 992 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R961.tape R961.word (explicit_masks _) R961.groups
      R961.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R961.weights by decide +kernel]
        exact R961.endpoints_ok) (sorted_of_strict _ R961.strict)

theorem row962 : RowHistogram (V2K14MovingAffine07.part8[2]) := by
  let r := V2K14MovingAffine07.part8[2]
  let s := Spectra.shape143
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R962.groups R962.strict
  · rw [show r.sourceIndex = 993 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R962.tape R962.word (explicit_masks _) R962.groups
      R962.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R962.weights by decide +kernel]
        exact R962.endpoints_ok) (sorted_of_strict _ R962.strict)

theorem row963 : RowHistogram (V2K14MovingAffine07.part8[3]) := by
  let r := V2K14MovingAffine07.part8[3]
  let s := Spectra.shape155
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R963.groups R963.strict
  · rw [show r.sourceIndex = 994 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R963.tape R963.word (explicit_masks _) R963.groups
      R963.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R963.weights by decide +kernel]
        exact R963.endpoints_ok) (sorted_of_strict _ R963.strict)

theorem row964 : RowHistogram (V2K14MovingAffine07.part8[4]) := by
  let r := V2K14MovingAffine07.part8[4]
  let s := Spectra.shape142
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R964.groups R964.strict
  · rw [show r.sourceIndex = 995 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R964.tape R964.word (explicit_masks _) R964.groups
      R964.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R964.weights by decide +kernel]
        exact R964.endpoints_ok) (sorted_of_strict _ R964.strict)

theorem row965 : RowHistogram (V2K14MovingAffine07.part8[5]) := by
  let r := V2K14MovingAffine07.part8[5]
  let s := Spectra.shape148
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R965.groups R965.strict
  · rw [show r.sourceIndex = 996 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R965.tape R965.word (explicit_masks _) R965.groups
      R965.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R965.weights by decide +kernel]
        exact R965.endpoints_ok) (sorted_of_strict _ R965.strict)

theorem row966 : RowHistogram (V2K14MovingAffine07.part8[6]) := by
  let r := V2K14MovingAffine07.part8[6]
  let s := Spectra.shape157
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R966.groups R966.strict
  · rw [show r.sourceIndex = 997 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R966.tape R966.word (explicit_masks _) R966.groups
      R966.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R966.weights by decide +kernel]
        exact R966.endpoints_ok) (sorted_of_strict _ R966.strict)

theorem row967 : RowHistogram (V2K14MovingAffine07.part8[7]) := by
  let r := V2K14MovingAffine07.part8[7]
  let s := Spectra.shape142
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R967.groups R967.strict
  · rw [show r.sourceIndex = 998 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R967.tape R967.word (explicit_masks _) R967.groups
      R967.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R967.weights by decide +kernel]
        exact R967.endpoints_ok) (sorted_of_strict _ R967.strict)

theorem V2K14GroupRows120_covered : ∀ r ∈ V2K14MovingAffine07.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row960
  · exact row961
  · exact row962
  · exact row963
  · exact row964
  · exact row965
  · exact row966
  · exact row967

end DistinctCycleLengths.V2K14Moving.GroupChecks
