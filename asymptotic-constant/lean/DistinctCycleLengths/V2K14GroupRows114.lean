module
public import DistinctCycleLengths.V2K14MovingAffine07
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0912
public import DistinctCycleLengths.V2K14Shape22
public import DistinctCycleLengths.V2K14GroupEvidence0913
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0914
public import DistinctCycleLengths.V2K14GroupEvidence0915
public import DistinctCycleLengths.V2K14GroupEvidence0916
public import DistinctCycleLengths.V2K14GroupEvidence0917
public import DistinctCycleLengths.V2K14GroupEvidence0918
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0919

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row912 : RowHistogram (V2K14MovingAffine07.part2[0]) := by
  let r := V2K14MovingAffine07.part2[0]
  let s := Spectra.shape90
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R912.groups R912.strict
  · rw [show r.sourceIndex = 943 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R912.tape R912.word (explicit_masks _) R912.groups
      R912.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R912.weights by decide +kernel]
        exact R912.endpoints_ok) (sorted_of_strict _ R912.strict)

theorem row913 : RowHistogram (V2K14MovingAffine07.part2[1]) := by
  let r := V2K14MovingAffine07.part2[1]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R913.groups R913.strict
  · rw [show r.sourceIndex = 944 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R913.tape R913.word (explicit_masks _) R913.groups
      R913.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R913.weights by decide +kernel]
        exact R913.endpoints_ok) (sorted_of_strict _ R913.strict)

theorem row914 : RowHistogram (V2K14MovingAffine07.part2[2]) := by
  let r := V2K14MovingAffine07.part2[2]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R914.groups R914.strict
  · rw [show r.sourceIndex = 945 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R914.tape R914.word (explicit_masks _) R914.groups
      R914.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R914.weights by decide +kernel]
        exact R914.endpoints_ok) (sorted_of_strict _ R914.strict)

theorem row915 : RowHistogram (V2K14MovingAffine07.part2[3]) := by
  let r := V2K14MovingAffine07.part2[3]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R915.groups R915.strict
  · rw [show r.sourceIndex = 946 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R915.tape R915.word (explicit_masks _) R915.groups
      R915.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R915.weights by decide +kernel]
        exact R915.endpoints_ok) (sorted_of_strict _ R915.strict)

theorem row916 : RowHistogram (V2K14MovingAffine07.part2[4]) := by
  let r := V2K14MovingAffine07.part2[4]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R916.groups R916.strict
  · rw [show r.sourceIndex = 947 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R916.tape R916.word (explicit_masks _) R916.groups
      R916.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R916.weights by decide +kernel]
        exact R916.endpoints_ok) (sorted_of_strict _ R916.strict)

theorem row917 : RowHistogram (V2K14MovingAffine07.part2[5]) := by
  let r := V2K14MovingAffine07.part2[5]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R917.groups R917.strict
  · rw [show r.sourceIndex = 948 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R917.tape R917.word (explicit_masks _) R917.groups
      R917.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R917.weights by decide +kernel]
        exact R917.endpoints_ok) (sorted_of_strict _ R917.strict)

theorem row918 : RowHistogram (V2K14MovingAffine07.part2[6]) := by
  let r := V2K14MovingAffine07.part2[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R918.groups R918.strict
  · rw [show r.sourceIndex = 949 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R918.tape R918.word (explicit_masks _) R918.groups
      R918.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R918.weights by decide +kernel]
        exact R918.endpoints_ok) (sorted_of_strict _ R918.strict)

theorem row919 : RowHistogram (V2K14MovingAffine07.part2[7]) := by
  let r := V2K14MovingAffine07.part2[7]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R919.groups R919.strict
  · rw [show r.sourceIndex = 950 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R919.tape R919.word (explicit_masks _) R919.groups
      R919.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R919.weights by decide +kernel]
        exact R919.endpoints_ok) (sorted_of_strict _ R919.strict)

theorem V2K14GroupRows114_covered : ∀ r ∈ V2K14MovingAffine07.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row912
  · exact row913
  · exact row914
  · exact row915
  · exact row916
  · exact row917
  · exact row918
  · exact row919

end DistinctCycleLengths.V2K14Moving.GroupChecks
