module
public import DistinctCycleLengths.V2K14MovingAffine15
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2032
public import DistinctCycleLengths.V2K14LargeTape320
public import DistinctCycleLengths.V2K14GroupEvidence2033
public import DistinctCycleLengths.V2K14GroupEvidence2034
public import DistinctCycleLengths.V2K14GroupEvidence2035
public import DistinctCycleLengths.V2K14GroupEvidence2036
public import DistinctCycleLengths.V2K14LargeTape101
public import DistinctCycleLengths.V2K14GroupEvidence2037
public import DistinctCycleLengths.V2K14GroupEvidence2038
public import DistinctCycleLengths.V2K14GroupEvidence2039
public import DistinctCycleLengths.V2K14LargeTape329

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2032 : RowHistogram (V2K14MovingAffine15.part14[0]) := by
  let r := V2K14MovingAffine15.part14[0]
  let s := (LargeSpectra.data320.complete LargeSpectra.valid320 LargeSpectra.unique320)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2032.groups R2032.strict
  · rw [show r.sourceIndex = 2076 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2032.tape R2032.word (canonical_masks LargeSpectra.data320 LargeSpectra.valid320 LargeSpectra.unique320 LargeSpectra.Tape320.bits LargeSpectra.Tape320.valid) R2032.groups
      R2032.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2032.weights by decide +kernel]
        exact R2032.endpoints_ok) (sorted_of_strict _ R2032.strict)

theorem row2033 : RowHistogram (V2K14MovingAffine15.part14[1]) := by
  let r := V2K14MovingAffine15.part14[1]
  let s := (LargeSpectra.data320.complete LargeSpectra.valid320 LargeSpectra.unique320)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2033.groups R2033.strict
  · rw [show r.sourceIndex = 2077 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2033.tape R2033.word (canonical_masks LargeSpectra.data320 LargeSpectra.valid320 LargeSpectra.unique320 LargeSpectra.Tape320.bits LargeSpectra.Tape320.valid) R2033.groups
      R2033.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2033.weights by decide +kernel]
        exact R2033.endpoints_ok) (sorted_of_strict _ R2033.strict)

theorem row2034 : RowHistogram (V2K14MovingAffine15.part14[2]) := by
  let r := V2K14MovingAffine15.part14[2]
  let s := (LargeSpectra.data320.complete LargeSpectra.valid320 LargeSpectra.unique320)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2034.groups R2034.strict
  · rw [show r.sourceIndex = 2078 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2034.tape R2034.word (canonical_masks LargeSpectra.data320 LargeSpectra.valid320 LargeSpectra.unique320 LargeSpectra.Tape320.bits LargeSpectra.Tape320.valid) R2034.groups
      R2034.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2034.weights by decide +kernel]
        exact R2034.endpoints_ok) (sorted_of_strict _ R2034.strict)

theorem row2035 : RowHistogram (V2K14MovingAffine15.part14[3]) := by
  let r := V2K14MovingAffine15.part14[3]
  let s := (LargeSpectra.data320.complete LargeSpectra.valid320 LargeSpectra.unique320)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2035.groups R2035.strict
  · rw [show r.sourceIndex = 2079 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2035.tape R2035.word (canonical_masks LargeSpectra.data320 LargeSpectra.valid320 LargeSpectra.unique320 LargeSpectra.Tape320.bits LargeSpectra.Tape320.valid) R2035.groups
      R2035.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2035.weights by decide +kernel]
        exact R2035.endpoints_ok) (sorted_of_strict _ R2035.strict)

theorem row2036 : RowHistogram (V2K14MovingAffine15.part14[4]) := by
  let r := V2K14MovingAffine15.part14[4]
  let s := (LargeSpectra.data101.complete LargeSpectra.valid101 LargeSpectra.unique101)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2036.groups R2036.strict
  · rw [show r.sourceIndex = 2080 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2036.tape R2036.word (canonical_masks LargeSpectra.data101 LargeSpectra.valid101 LargeSpectra.unique101 LargeSpectra.Tape101.bits LargeSpectra.Tape101.valid) R2036.groups
      R2036.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2036.weights by decide +kernel]
        exact R2036.endpoints_ok) (sorted_of_strict _ R2036.strict)

theorem row2037 : RowHistogram (V2K14MovingAffine15.part14[5]) := by
  let r := V2K14MovingAffine15.part14[5]
  let s := (LargeSpectra.data320.complete LargeSpectra.valid320 LargeSpectra.unique320)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2037.groups R2037.strict
  · rw [show r.sourceIndex = 2081 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2037.tape R2037.word (canonical_masks LargeSpectra.data320 LargeSpectra.valid320 LargeSpectra.unique320 LargeSpectra.Tape320.bits LargeSpectra.Tape320.valid) R2037.groups
      R2037.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2037.weights by decide +kernel]
        exact R2037.endpoints_ok) (sorted_of_strict _ R2037.strict)

theorem row2038 : RowHistogram (V2K14MovingAffine15.part14[6]) := by
  let r := V2K14MovingAffine15.part14[6]
  let s := (LargeSpectra.data320.complete LargeSpectra.valid320 LargeSpectra.unique320)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2038.groups R2038.strict
  · rw [show r.sourceIndex = 2082 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2038.tape R2038.word (canonical_masks LargeSpectra.data320 LargeSpectra.valid320 LargeSpectra.unique320 LargeSpectra.Tape320.bits LargeSpectra.Tape320.valid) R2038.groups
      R2038.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2038.weights by decide +kernel]
        exact R2038.endpoints_ok) (sorted_of_strict _ R2038.strict)

theorem row2039 : RowHistogram (V2K14MovingAffine15.part14[7]) := by
  let r := V2K14MovingAffine15.part14[7]
  let s := (LargeSpectra.data329.complete LargeSpectra.valid329 LargeSpectra.unique329)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2039.groups R2039.strict
  · rw [show r.sourceIndex = 2083 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2039.tape R2039.word (canonical_masks LargeSpectra.data329 LargeSpectra.valid329 LargeSpectra.unique329 LargeSpectra.Tape329.bits LargeSpectra.Tape329.valid) R2039.groups
      R2039.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2039.weights by decide +kernel]
        exact R2039.endpoints_ok) (sorted_of_strict _ R2039.strict)

theorem V2K14GroupRows254_covered : ∀ r ∈ V2K14MovingAffine15.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2032
  · exact row2033
  · exact row2034
  · exact row2035
  · exact row2036
  · exact row2037
  · exact row2038
  · exact row2039

end DistinctCycleLengths.V2K14Moving.GroupChecks
