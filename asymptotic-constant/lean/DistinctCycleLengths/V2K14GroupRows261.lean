module
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2088
public import DistinctCycleLengths.V2K14LargeTape066
public import DistinctCycleLengths.V2K14GroupEvidence2089
public import DistinctCycleLengths.V2K14GroupEvidence2090
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence2091
public import DistinctCycleLengths.V2K14GroupEvidence2092
public import DistinctCycleLengths.V2K14GroupEvidence2093
public import DistinctCycleLengths.V2K14GroupEvidence2094
public import DistinctCycleLengths.V2K14LargeTape028
public import DistinctCycleLengths.V2K14GroupEvidence2095

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2088 : RowHistogram (V2K14MovingAffine16.part5[0]) := by
  let r := V2K14MovingAffine16.part5[0]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2088.groups R2088.strict
  · rw [show r.sourceIndex = 2132 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2088.tape R2088.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2088.groups
      R2088.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2088.weights by decide +kernel]
        exact R2088.endpoints_ok) (sorted_of_strict _ R2088.strict)

theorem row2089 : RowHistogram (V2K14MovingAffine16.part5[1]) := by
  let r := V2K14MovingAffine16.part5[1]
  let s := (LargeSpectra.data66.complete LargeSpectra.valid66 LargeSpectra.unique66)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2089.groups R2089.strict
  · rw [show r.sourceIndex = 2133 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2089.tape R2089.word (canonical_masks LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2089.groups
      R2089.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2089.weights by decide +kernel]
        exact R2089.endpoints_ok) (sorted_of_strict _ R2089.strict)

theorem row2090 : RowHistogram (V2K14MovingAffine16.part5[2]) := by
  let r := V2K14MovingAffine16.part5[2]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2090.groups R2090.strict
  · rw [show r.sourceIndex = 2134 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2090.tape R2090.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2090.groups
      R2090.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2090.weights by decide +kernel]
        exact R2090.endpoints_ok) (sorted_of_strict _ R2090.strict)

theorem row2091 : RowHistogram (V2K14MovingAffine16.part5[3]) := by
  let r := V2K14MovingAffine16.part5[3]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2091.groups R2091.strict
  · rw [show r.sourceIndex = 2135 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2091.tape R2091.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2091.groups
      R2091.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2091.weights by decide +kernel]
        exact R2091.endpoints_ok) (sorted_of_strict _ R2091.strict)

theorem row2092 : RowHistogram (V2K14MovingAffine16.part5[4]) := by
  let r := V2K14MovingAffine16.part5[4]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2092.groups R2092.strict
  · rw [show r.sourceIndex = 2136 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2092.tape R2092.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2092.groups
      R2092.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2092.weights by decide +kernel]
        exact R2092.endpoints_ok) (sorted_of_strict _ R2092.strict)

theorem row2093 : RowHistogram (V2K14MovingAffine16.part5[5]) := by
  let r := V2K14MovingAffine16.part5[5]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2093.groups R2093.strict
  · rw [show r.sourceIndex = 2137 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2093.tape R2093.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2093.groups
      R2093.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2093.weights by decide +kernel]
        exact R2093.endpoints_ok) (sorted_of_strict _ R2093.strict)

theorem row2094 : RowHistogram (V2K14MovingAffine16.part5[6]) := by
  let r := V2K14MovingAffine16.part5[6]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2094.groups R2094.strict
  · rw [show r.sourceIndex = 2138 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2094.tape R2094.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R2094.groups
      R2094.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2094.weights by decide +kernel]
        exact R2094.endpoints_ok) (sorted_of_strict _ R2094.strict)

theorem row2095 : RowHistogram (V2K14MovingAffine16.part5[7]) := by
  let r := V2K14MovingAffine16.part5[7]
  let s := (LargeSpectra.data28.complete LargeSpectra.valid28 LargeSpectra.unique28)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2095.groups R2095.strict
  · rw [show r.sourceIndex = 2139 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2095.tape R2095.word (canonical_masks LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R2095.groups
      R2095.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2095.weights by decide +kernel]
        exact R2095.endpoints_ok) (sorted_of_strict _ R2095.strict)

theorem V2K14GroupRows261_covered : ∀ r ∈ V2K14MovingAffine16.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2088
  · exact row2089
  · exact row2090
  · exact row2091
  · exact row2092
  · exact row2093
  · exact row2094
  · exact row2095

end DistinctCycleLengths.V2K14Moving.GroupChecks
