module
public import DistinctCycleLengths.V2K14MovingAffine06
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0888
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence0889
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0890
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence0891
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0892
public import DistinctCycleLengths.V2K14GroupEvidence0893
public import DistinctCycleLengths.V2K14GroupEvidence0894
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence0895

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row888 : RowHistogram (V2K14MovingAffine06.part15[0]) := by
  let r := V2K14MovingAffine06.part15[0]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R888.groups R888.strict
  · rw [show r.sourceIndex = 919 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R888.tape R888.word (explicit_masks _) R888.groups
      R888.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R888.weights by decide +kernel]
        exact R888.endpoints_ok) (sorted_of_strict _ R888.strict)

theorem row889 : RowHistogram (V2K14MovingAffine06.part15[1]) := by
  let r := V2K14MovingAffine06.part15[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R889.groups R889.strict
  · rw [show r.sourceIndex = 920 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R889.tape R889.word (explicit_masks _) R889.groups
      R889.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R889.weights by decide +kernel]
        exact R889.endpoints_ok) (sorted_of_strict _ R889.strict)

theorem row890 : RowHistogram (V2K14MovingAffine06.part15[2]) := by
  let r := V2K14MovingAffine06.part15[2]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R890.groups R890.strict
  · rw [show r.sourceIndex = 921 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R890.tape R890.word (explicit_masks _) R890.groups
      R890.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R890.weights by decide +kernel]
        exact R890.endpoints_ok) (sorted_of_strict _ R890.strict)

theorem row891 : RowHistogram (V2K14MovingAffine06.part15[3]) := by
  let r := V2K14MovingAffine06.part15[3]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R891.groups R891.strict
  · rw [show r.sourceIndex = 922 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R891.tape R891.word (explicit_masks _) R891.groups
      R891.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R891.weights by decide +kernel]
        exact R891.endpoints_ok) (sorted_of_strict _ R891.strict)

theorem row892 : RowHistogram (V2K14MovingAffine06.part15[4]) := by
  let r := V2K14MovingAffine06.part15[4]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R892.groups R892.strict
  · rw [show r.sourceIndex = 923 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R892.tape R892.word (explicit_masks _) R892.groups
      R892.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R892.weights by decide +kernel]
        exact R892.endpoints_ok) (sorted_of_strict _ R892.strict)

theorem row893 : RowHistogram (V2K14MovingAffine06.part15[5]) := by
  let r := V2K14MovingAffine06.part15[5]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R893.groups R893.strict
  · rw [show r.sourceIndex = 924 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R893.tape R893.word (explicit_masks _) R893.groups
      R893.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R893.weights by decide +kernel]
        exact R893.endpoints_ok) (sorted_of_strict _ R893.strict)

theorem row894 : RowHistogram (V2K14MovingAffine06.part15[6]) := by
  let r := V2K14MovingAffine06.part15[6]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R894.groups R894.strict
  · rw [show r.sourceIndex = 925 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R894.tape R894.word (explicit_masks _) R894.groups
      R894.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R894.weights by decide +kernel]
        exact R894.endpoints_ok) (sorted_of_strict _ R894.strict)

theorem row895 : RowHistogram (V2K14MovingAffine06.part15[7]) := by
  let r := V2K14MovingAffine06.part15[7]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R895.groups R895.strict
  · rw [show r.sourceIndex = 926 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R895.tape R895.word (explicit_masks _) R895.groups
      R895.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R895.weights by decide +kernel]
        exact R895.endpoints_ok) (sorted_of_strict _ R895.strict)

theorem V2K14GroupRows111_covered : ∀ r ∈ V2K14MovingAffine06.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row888
  · exact row889
  · exact row890
  · exact row891
  · exact row892
  · exact row893
  · exact row894
  · exact row895

end DistinctCycleLengths.V2K14Moving.GroupChecks
