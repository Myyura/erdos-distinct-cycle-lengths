module
public import DistinctCycleLengths.V2K14MovingAffine07
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0976
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0977
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence0978
public import DistinctCycleLengths.V2K14GroupEvidence0979
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0980
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0981
public import DistinctCycleLengths.V2K14Shape27
public import DistinctCycleLengths.V2K14GroupEvidence0982
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0983
public import DistinctCycleLengths.V2K14Shape29

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row976 : RowHistogram (V2K14MovingAffine07.part10[0]) := by
  let r := V2K14MovingAffine07.part10[0]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R976.groups R976.strict
  · rw [show r.sourceIndex = 1007 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R976.tape R976.word (explicit_masks _) R976.groups
      R976.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R976.weights by decide +kernel]
        exact R976.endpoints_ok) (sorted_of_strict _ R976.strict)

theorem row977 : RowHistogram (V2K14MovingAffine07.part10[1]) := by
  let r := V2K14MovingAffine07.part10[1]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R977.groups R977.strict
  · rw [show r.sourceIndex = 1008 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R977.tape R977.word (explicit_masks _) R977.groups
      R977.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R977.weights by decide +kernel]
        exact R977.endpoints_ok) (sorted_of_strict _ R977.strict)

theorem row978 : RowHistogram (V2K14MovingAffine07.part10[2]) := by
  let r := V2K14MovingAffine07.part10[2]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R978.groups R978.strict
  · rw [show r.sourceIndex = 1009 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R978.tape R978.word (explicit_masks _) R978.groups
      R978.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R978.weights by decide +kernel]
        exact R978.endpoints_ok) (sorted_of_strict _ R978.strict)

theorem row979 : RowHistogram (V2K14MovingAffine07.part10[3]) := by
  let r := V2K14MovingAffine07.part10[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R979.groups R979.strict
  · rw [show r.sourceIndex = 1010 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R979.tape R979.word (explicit_masks _) R979.groups
      R979.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R979.weights by decide +kernel]
        exact R979.endpoints_ok) (sorted_of_strict _ R979.strict)

theorem row980 : RowHistogram (V2K14MovingAffine07.part10[4]) := by
  let r := V2K14MovingAffine07.part10[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R980.groups R980.strict
  · rw [show r.sourceIndex = 1011 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R980.tape R980.word (explicit_masks _) R980.groups
      R980.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R980.weights by decide +kernel]
        exact R980.endpoints_ok) (sorted_of_strict _ R980.strict)

theorem row981 : RowHistogram (V2K14MovingAffine07.part10[5]) := by
  let r := V2K14MovingAffine07.part10[5]
  let s := Spectra.shape108
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R981.groups R981.strict
  · rw [show r.sourceIndex = 1012 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R981.tape R981.word (explicit_masks _) R981.groups
      R981.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R981.weights by decide +kernel]
        exact R981.endpoints_ok) (sorted_of_strict _ R981.strict)

theorem row982 : RowHistogram (V2K14MovingAffine07.part10[6]) := by
  let r := V2K14MovingAffine07.part10[6]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R982.groups R982.strict
  · rw [show r.sourceIndex = 1013 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R982.tape R982.word (explicit_masks _) R982.groups
      R982.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R982.weights by decide +kernel]
        exact R982.endpoints_ok) (sorted_of_strict _ R982.strict)

theorem row983 : RowHistogram (V2K14MovingAffine07.part10[7]) := by
  let r := V2K14MovingAffine07.part10[7]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R983.groups R983.strict
  · rw [show r.sourceIndex = 1014 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R983.tape R983.word (explicit_masks _) R983.groups
      R983.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R983.weights by decide +kernel]
        exact R983.endpoints_ok) (sorted_of_strict _ R983.strict)

theorem V2K14GroupRows122_covered : ∀ r ∈ V2K14MovingAffine07.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row976
  · exact row977
  · exact row978
  · exact row979
  · exact row980
  · exact row981
  · exact row982
  · exact row983

end DistinctCycleLengths.V2K14Moving.GroupChecks
