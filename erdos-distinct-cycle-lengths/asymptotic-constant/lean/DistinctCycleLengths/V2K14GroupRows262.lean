module
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2096
public import DistinctCycleLengths.V2K14LargeTape058
public import DistinctCycleLengths.V2K14GroupEvidence2097
public import DistinctCycleLengths.V2K14LargeTape277
public import DistinctCycleLengths.V2K14GroupEvidence2098
public import DistinctCycleLengths.V2K14LargeTape022
public import DistinctCycleLengths.V2K14GroupEvidence2099
public import DistinctCycleLengths.V2K14GroupEvidence2100
public import DistinctCycleLengths.V2K14GroupEvidence2101
public import DistinctCycleLengths.V2K14LargeTape146
public import DistinctCycleLengths.V2K14GroupEvidence2102
public import DistinctCycleLengths.V2K14GroupEvidence2103
public import DistinctCycleLengths.V2K14LargeTape187

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2096 : RowHistogram (V2K14MovingAffine16.part6[0]) := by
  let r := V2K14MovingAffine16.part6[0]
  let s := (LargeSpectra.data58.complete LargeSpectra.valid58 LargeSpectra.unique58)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2096.groups R2096.strict
  · rw [show r.sourceIndex = 2140 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2096.tape R2096.word (canonical_masks LargeSpectra.data58 LargeSpectra.valid58 LargeSpectra.unique58 LargeSpectra.Tape058.bits LargeSpectra.Tape058.valid) R2096.groups
      R2096.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2096.weights by decide +kernel]
        exact R2096.endpoints_ok) (sorted_of_strict _ R2096.strict)

theorem row2097 : RowHistogram (V2K14MovingAffine16.part6[1]) := by
  let r := V2K14MovingAffine16.part6[1]
  let s := (LargeSpectra.data277.complete LargeSpectra.valid277 LargeSpectra.unique277)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2097.groups R2097.strict
  · rw [show r.sourceIndex = 2141 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2097.tape R2097.word (canonical_masks LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R2097.groups
      R2097.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2097.weights by decide +kernel]
        exact R2097.endpoints_ok) (sorted_of_strict _ R2097.strict)

theorem row2098 : RowHistogram (V2K14MovingAffine16.part6[2]) := by
  let r := V2K14MovingAffine16.part6[2]
  let s := (LargeSpectra.data22.complete LargeSpectra.valid22 LargeSpectra.unique22)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2098.groups R2098.strict
  · rw [show r.sourceIndex = 2142 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2098.tape R2098.word (canonical_masks LargeSpectra.data22 LargeSpectra.valid22 LargeSpectra.unique22 LargeSpectra.Tape022.bits LargeSpectra.Tape022.valid) R2098.groups
      R2098.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2098.weights by decide +kernel]
        exact R2098.endpoints_ok) (sorted_of_strict _ R2098.strict)

theorem row2099 : RowHistogram (V2K14MovingAffine16.part6[3]) := by
  let r := V2K14MovingAffine16.part6[3]
  let s := (LargeSpectra.data22.complete LargeSpectra.valid22 LargeSpectra.unique22)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2099.groups R2099.strict
  · rw [show r.sourceIndex = 2143 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2099.tape R2099.word (canonical_masks LargeSpectra.data22 LargeSpectra.valid22 LargeSpectra.unique22 LargeSpectra.Tape022.bits LargeSpectra.Tape022.valid) R2099.groups
      R2099.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2099.weights by decide +kernel]
        exact R2099.endpoints_ok) (sorted_of_strict _ R2099.strict)

theorem row2100 : RowHistogram (V2K14MovingAffine16.part6[4]) := by
  let r := V2K14MovingAffine16.part6[4]
  let s := (LargeSpectra.data22.complete LargeSpectra.valid22 LargeSpectra.unique22)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2100.groups R2100.strict
  · rw [show r.sourceIndex = 2144 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2100.tape R2100.word (canonical_masks LargeSpectra.data22 LargeSpectra.valid22 LargeSpectra.unique22 LargeSpectra.Tape022.bits LargeSpectra.Tape022.valid) R2100.groups
      R2100.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2100.weights by decide +kernel]
        exact R2100.endpoints_ok) (sorted_of_strict _ R2100.strict)

theorem row2101 : RowHistogram (V2K14MovingAffine16.part6[5]) := by
  let r := V2K14MovingAffine16.part6[5]
  let s := (LargeSpectra.data146.complete LargeSpectra.valid146 LargeSpectra.unique146)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2101.groups R2101.strict
  · rw [show r.sourceIndex = 2145 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2101.tape R2101.word (canonical_masks LargeSpectra.data146 LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid) R2101.groups
      R2101.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2101.weights by decide +kernel]
        exact R2101.endpoints_ok) (sorted_of_strict _ R2101.strict)

theorem row2102 : RowHistogram (V2K14MovingAffine16.part6[6]) := by
  let r := V2K14MovingAffine16.part6[6]
  let s := (LargeSpectra.data146.complete LargeSpectra.valid146 LargeSpectra.unique146)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2102.groups R2102.strict
  · rw [show r.sourceIndex = 2146 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2102.tape R2102.word (canonical_masks LargeSpectra.data146 LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid) R2102.groups
      R2102.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2102.weights by decide +kernel]
        exact R2102.endpoints_ok) (sorted_of_strict _ R2102.strict)

theorem row2103 : RowHistogram (V2K14MovingAffine16.part6[7]) := by
  let r := V2K14MovingAffine16.part6[7]
  let s := (LargeSpectra.data187.complete LargeSpectra.valid187 LargeSpectra.unique187)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2103.groups R2103.strict
  · rw [show r.sourceIndex = 2147 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2103.tape R2103.word (canonical_masks LargeSpectra.data187 LargeSpectra.valid187 LargeSpectra.unique187 LargeSpectra.Tape187.bits LargeSpectra.Tape187.valid) R2103.groups
      R2103.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2103.weights by decide +kernel]
        exact R2103.endpoints_ok) (sorted_of_strict _ R2103.strict)

theorem V2K14GroupRows262_covered : ∀ r ∈ V2K14MovingAffine16.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2096
  · exact row2097
  · exact row2098
  · exact row2099
  · exact row2100
  · exact row2101
  · exact row2102
  · exact row2103

end DistinctCycleLengths.V2K14Moving.GroupChecks
