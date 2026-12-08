module
public import DistinctCycleLengths.V2K14MovingAffine07
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0936
public import DistinctCycleLengths.V2K14Shape11
public import DistinctCycleLengths.V2K14GroupEvidence0937
public import DistinctCycleLengths.V2K14Shape30
public import DistinctCycleLengths.V2K14GroupEvidence0938
public import DistinctCycleLengths.V2K14Shape16
public import DistinctCycleLengths.V2K14GroupEvidence0939
public import DistinctCycleLengths.V2K14Shape13
public import DistinctCycleLengths.V2K14GroupEvidence0940
public import DistinctCycleLengths.V2K14Shape35
public import DistinctCycleLengths.V2K14GroupEvidence0941
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0942
public import DistinctCycleLengths.V2K14Shape23
public import DistinctCycleLengths.V2K14GroupEvidence0943
public import DistinctCycleLengths.V2K14Shape20

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row936 : RowHistogram (V2K14MovingAffine07.part5[0]) := by
  let r := V2K14MovingAffine07.part5[0]
  let s := Spectra.shape45
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R936.groups R936.strict
  · rw [show r.sourceIndex = 967 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R936.tape R936.word (explicit_masks _) R936.groups
      R936.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R936.weights by decide +kernel]
        exact R936.endpoints_ok) (sorted_of_strict _ R936.strict)

theorem row937 : RowHistogram (V2K14MovingAffine07.part5[1]) := by
  let r := V2K14MovingAffine07.part5[1]
  let s := Spectra.shape120
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R937.groups R937.strict
  · rw [show r.sourceIndex = 968 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R937.tape R937.word (explicit_masks _) R937.groups
      R937.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R937.weights by decide +kernel]
        exact R937.endpoints_ok) (sorted_of_strict _ R937.strict)

theorem row938 : RowHistogram (V2K14MovingAffine07.part5[2]) := by
  let r := V2K14MovingAffine07.part5[2]
  let s := Spectra.shape67
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R938.groups R938.strict
  · rw [show r.sourceIndex = 969 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R938.tape R938.word (explicit_masks _) R938.groups
      R938.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R938.weights by decide +kernel]
        exact R938.endpoints_ok) (sorted_of_strict _ R938.strict)

theorem row939 : RowHistogram (V2K14MovingAffine07.part5[3]) := by
  let r := V2K14MovingAffine07.part5[3]
  let s := Spectra.shape54
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R939.groups R939.strict
  · rw [show r.sourceIndex = 970 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R939.tape R939.word (explicit_masks _) R939.groups
      R939.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R939.weights by decide +kernel]
        exact R939.endpoints_ok) (sorted_of_strict _ R939.strict)

theorem row940 : RowHistogram (V2K14MovingAffine07.part5[4]) := by
  let r := V2K14MovingAffine07.part5[4]
  let s := Spectra.shape143
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R940.groups R940.strict
  · rw [show r.sourceIndex = 971 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R940.tape R940.word (explicit_masks _) R940.groups
      R940.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R940.weights by decide +kernel]
        exact R940.endpoints_ok) (sorted_of_strict _ R940.strict)

theorem row941 : RowHistogram (V2K14MovingAffine07.part5[5]) := by
  let r := V2K14MovingAffine07.part5[5]
  let s := Spectra.shape71
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R941.groups R941.strict
  · rw [show r.sourceIndex = 972 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R941.tape R941.word (explicit_masks _) R941.groups
      R941.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R941.weights by decide +kernel]
        exact R941.endpoints_ok) (sorted_of_strict _ R941.strict)

theorem row942 : RowHistogram (V2K14MovingAffine07.part5[6]) := by
  let r := V2K14MovingAffine07.part5[6]
  let s := Spectra.shape93
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R942.groups R942.strict
  · rw [show r.sourceIndex = 973 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R942.tape R942.word (explicit_masks _) R942.groups
      R942.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R942.weights by decide +kernel]
        exact R942.endpoints_ok) (sorted_of_strict _ R942.strict)

theorem row943 : RowHistogram (V2K14MovingAffine07.part5[7]) := by
  let r := V2K14MovingAffine07.part5[7]
  let s := Spectra.shape83
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R943.groups R943.strict
  · rw [show r.sourceIndex = 974 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R943.tape R943.word (explicit_masks _) R943.groups
      R943.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R943.weights by decide +kernel]
        exact R943.endpoints_ok) (sorted_of_strict _ R943.strict)

theorem V2K14GroupRows117_covered : ∀ r ∈ V2K14MovingAffine07.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row936
  · exact row937
  · exact row938
  · exact row939
  · exact row940
  · exact row941
  · exact row942
  · exact row943

end DistinctCycleLengths.V2K14Moving.GroupChecks
