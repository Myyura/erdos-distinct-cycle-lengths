module
public import DistinctCycleLengths.V2K14MovingAffine07
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0952
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0953
public import DistinctCycleLengths.V2K14Shape14
public import DistinctCycleLengths.V2K14GroupEvidence0954
public import DistinctCycleLengths.V2K14Shape35
public import DistinctCycleLengths.V2K14GroupEvidence0955
public import DistinctCycleLengths.V2K14GroupEvidence0956
public import DistinctCycleLengths.V2K14Shape38
public import DistinctCycleLengths.V2K14GroupEvidence0957
public import DistinctCycleLengths.V2K14GroupEvidence0958
public import DistinctCycleLengths.V2K14GroupEvidence0959

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row952 : RowHistogram (V2K14MovingAffine07.part7[0]) := by
  let r := V2K14MovingAffine07.part7[0]
  let s := Spectra.shape71
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R952.groups R952.strict
  · rw [show r.sourceIndex = 983 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R952.tape R952.word (explicit_masks _) R952.groups
      R952.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R952.weights by decide +kernel]
        exact R952.endpoints_ok) (sorted_of_strict _ R952.strict)

theorem row953 : RowHistogram (V2K14MovingAffine07.part7[1]) := by
  let r := V2K14MovingAffine07.part7[1]
  let s := Spectra.shape57
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R953.groups R953.strict
  · rw [show r.sourceIndex = 984 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R953.tape R953.word (explicit_masks _) R953.groups
      R953.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R953.weights by decide +kernel]
        exact R953.endpoints_ok) (sorted_of_strict _ R953.strict)

theorem row954 : RowHistogram (V2K14MovingAffine07.part7[2]) := by
  let r := V2K14MovingAffine07.part7[2]
  let s := Spectra.shape142
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R954.groups R954.strict
  · rw [show r.sourceIndex = 985 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R954.tape R954.word (explicit_masks _) R954.groups
      R954.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R954.weights by decide +kernel]
        exact R954.endpoints_ok) (sorted_of_strict _ R954.strict)

theorem row955 : RowHistogram (V2K14MovingAffine07.part7[3]) := by
  let r := V2K14MovingAffine07.part7[3]
  let s := Spectra.shape143
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R955.groups R955.strict
  · rw [show r.sourceIndex = 986 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R955.tape R955.word (explicit_masks _) R955.groups
      R955.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R955.weights by decide +kernel]
        exact R955.endpoints_ok) (sorted_of_strict _ R955.strict)

theorem row956 : RowHistogram (V2K14MovingAffine07.part7[4]) := by
  let r := V2K14MovingAffine07.part7[4]
  let s := Spectra.shape155
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R956.groups R956.strict
  · rw [show r.sourceIndex = 987 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R956.tape R956.word (explicit_masks _) R956.groups
      R956.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R956.weights by decide +kernel]
        exact R956.endpoints_ok) (sorted_of_strict _ R956.strict)

theorem row957 : RowHistogram (V2K14MovingAffine07.part7[5]) := by
  let r := V2K14MovingAffine07.part7[5]
  let s := Spectra.shape143
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R957.groups R957.strict
  · rw [show r.sourceIndex = 988 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R957.tape R957.word (explicit_masks _) R957.groups
      R957.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R957.weights by decide +kernel]
        exact R957.endpoints_ok) (sorted_of_strict _ R957.strict)

theorem row958 : RowHistogram (V2K14MovingAffine07.part7[6]) := by
  let r := V2K14MovingAffine07.part7[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R958.groups R958.strict
  · rw [show r.sourceIndex = 989 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R958.tape R958.word (explicit_masks _) R958.groups
      R958.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R958.weights by decide +kernel]
        exact R958.endpoints_ok) (sorted_of_strict _ R958.strict)

theorem row959 : RowHistogram (V2K14MovingAffine07.part7[7]) := by
  let r := V2K14MovingAffine07.part7[7]
  let s := Spectra.shape143
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R959.groups R959.strict
  · rw [show r.sourceIndex = 990 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R959.tape R959.word (explicit_masks _) R959.groups
      R959.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R959.weights by decide +kernel]
        exact R959.endpoints_ok) (sorted_of_strict _ R959.strict)

theorem V2K14GroupRows119_covered : ∀ r ∈ V2K14MovingAffine07.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row952
  · exact row953
  · exact row954
  · exact row955
  · exact row956
  · exact row957
  · exact row958
  · exact row959

end DistinctCycleLengths.V2K14Moving.GroupChecks
