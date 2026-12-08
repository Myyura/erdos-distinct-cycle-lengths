module
public import DistinctCycleLengths.V2K14MovingAffine06
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0840
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0841
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence0842
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence0843
public import DistinctCycleLengths.V2K14GroupEvidence0844
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0845
public import DistinctCycleLengths.V2K14GroupEvidence0846
public import DistinctCycleLengths.V2K14Shape10
public import DistinctCycleLengths.V2K14GroupEvidence0847
public import DistinctCycleLengths.V2K14Shape12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row840 : RowHistogram (V2K14MovingAffine06.part9[0]) := by
  let r := V2K14MovingAffine06.part9[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R840.groups R840.strict
  · rw [show r.sourceIndex = 871 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R840.tape R840.word (explicit_masks _) R840.groups
      R840.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R840.weights by decide +kernel]
        exact R840.endpoints_ok) (sorted_of_strict _ R840.strict)

theorem row841 : RowHistogram (V2K14MovingAffine06.part9[1]) := by
  let r := V2K14MovingAffine06.part9[1]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R841.groups R841.strict
  · rw [show r.sourceIndex = 872 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R841.tape R841.word (explicit_masks _) R841.groups
      R841.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R841.weights by decide +kernel]
        exact R841.endpoints_ok) (sorted_of_strict _ R841.strict)

theorem row842 : RowHistogram (V2K14MovingAffine06.part9[2]) := by
  let r := V2K14MovingAffine06.part9[2]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R842.groups R842.strict
  · rw [show r.sourceIndex = 873 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R842.tape R842.word (explicit_masks _) R842.groups
      R842.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R842.weights by decide +kernel]
        exact R842.endpoints_ok) (sorted_of_strict _ R842.strict)

theorem row843 : RowHistogram (V2K14MovingAffine06.part9[3]) := by
  let r := V2K14MovingAffine06.part9[3]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R843.groups R843.strict
  · rw [show r.sourceIndex = 874 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R843.tape R843.word (explicit_masks _) R843.groups
      R843.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R843.weights by decide +kernel]
        exact R843.endpoints_ok) (sorted_of_strict _ R843.strict)

theorem row844 : RowHistogram (V2K14MovingAffine06.part9[4]) := by
  let r := V2K14MovingAffine06.part9[4]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R844.groups R844.strict
  · rw [show r.sourceIndex = 875 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R844.tape R844.word (explicit_masks _) R844.groups
      R844.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R844.weights by decide +kernel]
        exact R844.endpoints_ok) (sorted_of_strict _ R844.strict)

theorem row845 : RowHistogram (V2K14MovingAffine06.part9[5]) := by
  let r := V2K14MovingAffine06.part9[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R845.groups R845.strict
  · rw [show r.sourceIndex = 876 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R845.tape R845.word (explicit_masks _) R845.groups
      R845.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R845.weights by decide +kernel]
        exact R845.endpoints_ok) (sorted_of_strict _ R845.strict)

theorem row846 : RowHistogram (V2K14MovingAffine06.part9[6]) := by
  let r := V2K14MovingAffine06.part9[6]
  let s := Spectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R846.groups R846.strict
  · rw [show r.sourceIndex = 877 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R846.tape R846.word (explicit_masks _) R846.groups
      R846.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R846.weights by decide +kernel]
        exact R846.endpoints_ok) (sorted_of_strict _ R846.strict)

theorem row847 : RowHistogram (V2K14MovingAffine06.part9[7]) := by
  let r := V2K14MovingAffine06.part9[7]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R847.groups R847.strict
  · rw [show r.sourceIndex = 878 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R847.tape R847.word (explicit_masks _) R847.groups
      R847.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R847.weights by decide +kernel]
        exact R847.endpoints_ok) (sorted_of_strict _ R847.strict)

theorem V2K14GroupRows105_covered : ∀ r ∈ V2K14MovingAffine06.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row840
  · exact row841
  · exact row842
  · exact row843
  · exact row844
  · exact row845
  · exact row846
  · exact row847

end DistinctCycleLengths.V2K14Moving.GroupChecks
