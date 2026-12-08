module
public import DistinctCycleLengths.V2K14MovingAffine07
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0928
public import DistinctCycleLengths.V2K14Shape21
public import DistinctCycleLengths.V2K14GroupEvidence0929
public import DistinctCycleLengths.V2K14Shape14
public import DistinctCycleLengths.V2K14GroupEvidence0930
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0931
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence0932
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0933
public import DistinctCycleLengths.V2K14GroupEvidence0934
public import DistinctCycleLengths.V2K14Shape16
public import DistinctCycleLengths.V2K14GroupEvidence0935
public import DistinctCycleLengths.V2K14Shape35

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row928 : RowHistogram (V2K14MovingAffine07.part4[0]) := by
  let r := V2K14MovingAffine07.part4[0]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R928.groups R928.strict
  · rw [show r.sourceIndex = 959 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R928.tape R928.word (explicit_masks _) R928.groups
      R928.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R928.weights by decide +kernel]
        exact R928.endpoints_ok) (sorted_of_strict _ R928.strict)

theorem row929 : RowHistogram (V2K14MovingAffine07.part4[1]) := by
  let r := V2K14MovingAffine07.part4[1]
  let s := Spectra.shape59
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R929.groups R929.strict
  · rw [show r.sourceIndex = 960 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R929.tape R929.word (explicit_masks _) R929.groups
      R929.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R929.weights by decide +kernel]
        exact R929.endpoints_ok) (sorted_of_strict _ R929.strict)

theorem row930 : RowHistogram (V2K14MovingAffine07.part4[2]) := by
  let r := V2K14MovingAffine07.part4[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R930.groups R930.strict
  · rw [show r.sourceIndex = 961 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R930.tape R930.word (explicit_masks _) R930.groups
      R930.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R930.weights by decide +kernel]
        exact R930.endpoints_ok) (sorted_of_strict _ R930.strict)

theorem row931 : RowHistogram (V2K14MovingAffine07.part4[3]) := by
  let r := V2K14MovingAffine07.part4[3]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R931.groups R931.strict
  · rw [show r.sourceIndex = 962 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R931.tape R931.word (explicit_masks _) R931.groups
      R931.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R931.weights by decide +kernel]
        exact R931.endpoints_ok) (sorted_of_strict _ R931.strict)

theorem row932 : RowHistogram (V2K14MovingAffine07.part4[4]) := by
  let r := V2K14MovingAffine07.part4[4]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R932.groups R932.strict
  · rw [show r.sourceIndex = 963 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R932.tape R932.word (explicit_masks _) R932.groups
      R932.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R932.weights by decide +kernel]
        exact R932.endpoints_ok) (sorted_of_strict _ R932.strict)

theorem row933 : RowHistogram (V2K14MovingAffine07.part4[5]) := by
  let r := V2K14MovingAffine07.part4[5]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R933.groups R933.strict
  · rw [show r.sourceIndex = 964 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R933.tape R933.word (explicit_masks _) R933.groups
      R933.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R933.weights by decide +kernel]
        exact R933.endpoints_ok) (sorted_of_strict _ R933.strict)

theorem row934 : RowHistogram (V2K14MovingAffine07.part4[6]) := by
  let r := V2K14MovingAffine07.part4[6]
  let s := Spectra.shape67
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R934.groups R934.strict
  · rw [show r.sourceIndex = 965 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R934.tape R934.word (explicit_masks _) R934.groups
      R934.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R934.weights by decide +kernel]
        exact R934.endpoints_ok) (sorted_of_strict _ R934.strict)

theorem row935 : RowHistogram (V2K14MovingAffine07.part4[7]) := by
  let r := V2K14MovingAffine07.part4[7]
  let s := Spectra.shape142
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R935.groups R935.strict
  · rw [show r.sourceIndex = 966 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R935.tape R935.word (explicit_masks _) R935.groups
      R935.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R935.weights by decide +kernel]
        exact R935.endpoints_ok) (sorted_of_strict _ R935.strict)

theorem V2K14GroupRows116_covered : ∀ r ∈ V2K14MovingAffine07.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row928
  · exact row929
  · exact row930
  · exact row931
  · exact row932
  · exact row933
  · exact row934
  · exact row935

end DistinctCycleLengths.V2K14Moving.GroupChecks
