module
public import DistinctCycleLengths.V2K14MovingAffine07
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0992
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0993
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0994
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0995
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0996
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence0997
public import DistinctCycleLengths.V2K14GroupEvidence0998
public import DistinctCycleLengths.V2K14GroupEvidence0999

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row992 : RowHistogram (V2K14MovingAffine07.part12[0]) := by
  let r := V2K14MovingAffine07.part12[0]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R992.groups R992.strict
  · rw [show r.sourceIndex = 1023 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R992.tape R992.word (explicit_masks _) R992.groups
      R992.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R992.weights by decide +kernel]
        exact R992.endpoints_ok) (sorted_of_strict _ R992.strict)

theorem row993 : RowHistogram (V2K14MovingAffine07.part12[1]) := by
  let r := V2K14MovingAffine07.part12[1]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R993.groups R993.strict
  · rw [show r.sourceIndex = 1024 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R993.tape R993.word (explicit_masks _) R993.groups
      R993.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R993.weights by decide +kernel]
        exact R993.endpoints_ok) (sorted_of_strict _ R993.strict)

theorem row994 : RowHistogram (V2K14MovingAffine07.part12[2]) := by
  let r := V2K14MovingAffine07.part12[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R994.groups R994.strict
  · rw [show r.sourceIndex = 1025 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R994.tape R994.word (explicit_masks _) R994.groups
      R994.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R994.weights by decide +kernel]
        exact R994.endpoints_ok) (sorted_of_strict _ R994.strict)

theorem row995 : RowHistogram (V2K14MovingAffine07.part12[3]) := by
  let r := V2K14MovingAffine07.part12[3]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R995.groups R995.strict
  · rw [show r.sourceIndex = 1026 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R995.tape R995.word (explicit_masks _) R995.groups
      R995.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R995.weights by decide +kernel]
        exact R995.endpoints_ok) (sorted_of_strict _ R995.strict)

theorem row996 : RowHistogram (V2K14MovingAffine07.part12[4]) := by
  let r := V2K14MovingAffine07.part12[4]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R996.groups R996.strict
  · rw [show r.sourceIndex = 1027 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R996.tape R996.word (explicit_masks _) R996.groups
      R996.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R996.weights by decide +kernel]
        exact R996.endpoints_ok) (sorted_of_strict _ R996.strict)

theorem row997 : RowHistogram (V2K14MovingAffine07.part12[5]) := by
  let r := V2K14MovingAffine07.part12[5]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R997.groups R997.strict
  · rw [show r.sourceIndex = 1028 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R997.tape R997.word (explicit_masks _) R997.groups
      R997.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R997.weights by decide +kernel]
        exact R997.endpoints_ok) (sorted_of_strict _ R997.strict)

theorem row998 : RowHistogram (V2K14MovingAffine07.part12[6]) := by
  let r := V2K14MovingAffine07.part12[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R998.groups R998.strict
  · rw [show r.sourceIndex = 1029 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R998.tape R998.word (explicit_masks _) R998.groups
      R998.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R998.weights by decide +kernel]
        exact R998.endpoints_ok) (sorted_of_strict _ R998.strict)

theorem row999 : RowHistogram (V2K14MovingAffine07.part12[7]) := by
  let r := V2K14MovingAffine07.part12[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R999.groups R999.strict
  · rw [show r.sourceIndex = 1030 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R999.tape R999.word (explicit_masks _) R999.groups
      R999.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R999.weights by decide +kernel]
        exact R999.endpoints_ok) (sorted_of_strict _ R999.strict)

theorem V2K14GroupRows124_covered : ∀ r ∈ V2K14MovingAffine07.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row992
  · exact row993
  · exact row994
  · exact row995
  · exact row996
  · exact row997
  · exact row998
  · exact row999

end DistinctCycleLengths.V2K14Moving.GroupChecks
