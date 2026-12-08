module
public import DistinctCycleLengths.V2K14MovingAffine06
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0824
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence0825
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence0826
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0827
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0828
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0829
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence0830
public import DistinctCycleLengths.V2K14GroupEvidence0831

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row824 : RowHistogram (V2K14MovingAffine06.part7[0]) := by
  let r := V2K14MovingAffine06.part7[0]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R824.groups R824.strict
  · rw [show r.sourceIndex = 855 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R824.tape R824.word (explicit_masks _) R824.groups
      R824.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R824.weights by decide +kernel]
        exact R824.endpoints_ok) (sorted_of_strict _ R824.strict)

theorem row825 : RowHistogram (V2K14MovingAffine06.part7[1]) := by
  let r := V2K14MovingAffine06.part7[1]
  let s := Spectra.shape101
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R825.groups R825.strict
  · rw [show r.sourceIndex = 856 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R825.tape R825.word (explicit_masks _) R825.groups
      R825.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R825.weights by decide +kernel]
        exact R825.endpoints_ok) (sorted_of_strict _ R825.strict)

theorem row826 : RowHistogram (V2K14MovingAffine06.part7[2]) := by
  let r := V2K14MovingAffine06.part7[2]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R826.groups R826.strict
  · rw [show r.sourceIndex = 857 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R826.tape R826.word (explicit_masks _) R826.groups
      R826.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R826.weights by decide +kernel]
        exact R826.endpoints_ok) (sorted_of_strict _ R826.strict)

theorem row827 : RowHistogram (V2K14MovingAffine06.part7[3]) := by
  let r := V2K14MovingAffine06.part7[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R827.groups R827.strict
  · rw [show r.sourceIndex = 858 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R827.tape R827.word (explicit_masks _) R827.groups
      R827.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R827.weights by decide +kernel]
        exact R827.endpoints_ok) (sorted_of_strict _ R827.strict)

theorem row828 : RowHistogram (V2K14MovingAffine06.part7[4]) := by
  let r := V2K14MovingAffine06.part7[4]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R828.groups R828.strict
  · rw [show r.sourceIndex = 859 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R828.tape R828.word (explicit_masks _) R828.groups
      R828.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R828.weights by decide +kernel]
        exact R828.endpoints_ok) (sorted_of_strict _ R828.strict)

theorem row829 : RowHistogram (V2K14MovingAffine06.part7[5]) := by
  let r := V2K14MovingAffine06.part7[5]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R829.groups R829.strict
  · rw [show r.sourceIndex = 860 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R829.tape R829.word (explicit_masks _) R829.groups
      R829.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R829.weights by decide +kernel]
        exact R829.endpoints_ok) (sorted_of_strict _ R829.strict)

theorem row830 : RowHistogram (V2K14MovingAffine06.part7[6]) := by
  let r := V2K14MovingAffine06.part7[6]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R830.groups R830.strict
  · rw [show r.sourceIndex = 861 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R830.tape R830.word (explicit_masks _) R830.groups
      R830.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R830.weights by decide +kernel]
        exact R830.endpoints_ok) (sorted_of_strict _ R830.strict)

theorem row831 : RowHistogram (V2K14MovingAffine06.part7[7]) := by
  let r := V2K14MovingAffine06.part7[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R831.groups R831.strict
  · rw [show r.sourceIndex = 862 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R831.tape R831.word (explicit_masks _) R831.groups
      R831.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R831.weights by decide +kernel]
        exact R831.endpoints_ok) (sorted_of_strict _ R831.strict)

theorem V2K14GroupRows103_covered : ∀ r ∈ V2K14MovingAffine06.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row824
  · exact row825
  · exact row826
  · exact row827
  · exact row828
  · exact row829
  · exact row830
  · exact row831

end DistinctCycleLengths.V2K14Moving.GroupChecks
