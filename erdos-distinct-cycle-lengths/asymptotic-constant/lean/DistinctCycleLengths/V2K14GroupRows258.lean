module
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2064
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence2065
public import DistinctCycleLengths.V2K14LargeTape213
public import DistinctCycleLengths.V2K14GroupEvidence2066
public import DistinctCycleLengths.V2K14GroupEvidence2067
public import DistinctCycleLengths.V2K14GroupEvidence2068
public import DistinctCycleLengths.V2K14GroupEvidence2069
public import DistinctCycleLengths.V2K14GroupEvidence2070
public import DistinctCycleLengths.V2K14GroupEvidence2071
public import DistinctCycleLengths.V2K14LargeTape278

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2064 : RowHistogram (V2K14MovingAffine16.part2[0]) := by
  let r := V2K14MovingAffine16.part2[0]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2064.groups R2064.strict
  · rw [show r.sourceIndex = 2108 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2064.tape R2064.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2064.groups
      R2064.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2064.weights by decide +kernel]
        exact R2064.endpoints_ok) (sorted_of_strict _ R2064.strict)

theorem row2065 : RowHistogram (V2K14MovingAffine16.part2[1]) := by
  let r := V2K14MovingAffine16.part2[1]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2065.groups R2065.strict
  · rw [show r.sourceIndex = 2109 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2065.tape R2065.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R2065.groups
      R2065.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2065.weights by decide +kernel]
        exact R2065.endpoints_ok) (sorted_of_strict _ R2065.strict)

theorem row2066 : RowHistogram (V2K14MovingAffine16.part2[2]) := by
  let r := V2K14MovingAffine16.part2[2]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2066.groups R2066.strict
  · rw [show r.sourceIndex = 2110 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2066.tape R2066.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2066.groups
      R2066.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2066.weights by decide +kernel]
        exact R2066.endpoints_ok) (sorted_of_strict _ R2066.strict)

theorem row2067 : RowHistogram (V2K14MovingAffine16.part2[3]) := by
  let r := V2K14MovingAffine16.part2[3]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2067.groups R2067.strict
  · rw [show r.sourceIndex = 2111 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2067.tape R2067.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2067.groups
      R2067.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2067.weights by decide +kernel]
        exact R2067.endpoints_ok) (sorted_of_strict _ R2067.strict)

theorem row2068 : RowHistogram (V2K14MovingAffine16.part2[4]) := by
  let r := V2K14MovingAffine16.part2[4]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2068.groups R2068.strict
  · rw [show r.sourceIndex = 2112 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2068.tape R2068.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2068.groups
      R2068.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2068.weights by decide +kernel]
        exact R2068.endpoints_ok) (sorted_of_strict _ R2068.strict)

theorem row2069 : RowHistogram (V2K14MovingAffine16.part2[5]) := by
  let r := V2K14MovingAffine16.part2[5]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2069.groups R2069.strict
  · rw [show r.sourceIndex = 2113 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2069.tape R2069.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2069.groups
      R2069.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2069.weights by decide +kernel]
        exact R2069.endpoints_ok) (sorted_of_strict _ R2069.strict)

theorem row2070 : RowHistogram (V2K14MovingAffine16.part2[6]) := by
  let r := V2K14MovingAffine16.part2[6]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2070.groups R2070.strict
  · rw [show r.sourceIndex = 2114 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2070.tape R2070.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2070.groups
      R2070.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2070.weights by decide +kernel]
        exact R2070.endpoints_ok) (sorted_of_strict _ R2070.strict)

theorem row2071 : RowHistogram (V2K14MovingAffine16.part2[7]) := by
  let r := V2K14MovingAffine16.part2[7]
  let s := (LargeSpectra.data278.complete LargeSpectra.valid278 LargeSpectra.unique278)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2071.groups R2071.strict
  · rw [show r.sourceIndex = 2115 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2071.tape R2071.word (canonical_masks LargeSpectra.data278 LargeSpectra.valid278 LargeSpectra.unique278 LargeSpectra.Tape278.bits LargeSpectra.Tape278.valid) R2071.groups
      R2071.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2071.weights by decide +kernel]
        exact R2071.endpoints_ok) (sorted_of_strict _ R2071.strict)

theorem V2K14GroupRows258_covered : ∀ r ∈ V2K14MovingAffine16.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2064
  · exact row2065
  · exact row2066
  · exact row2067
  · exact row2068
  · exact row2069
  · exact row2070
  · exact row2071

end DistinctCycleLengths.V2K14Moving.GroupChecks
