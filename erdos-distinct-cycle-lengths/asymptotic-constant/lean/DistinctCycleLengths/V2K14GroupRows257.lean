module
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2056
public import DistinctCycleLengths.V2K14LargeTape058
public import DistinctCycleLengths.V2K14GroupEvidence2057
public import DistinctCycleLengths.V2K14GroupEvidence2058
public import DistinctCycleLengths.V2K14LargeTape213
public import DistinctCycleLengths.V2K14GroupEvidence2059
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence2060
public import DistinctCycleLengths.V2K14GroupEvidence2061
public import DistinctCycleLengths.V2K14GroupEvidence2062
public import DistinctCycleLengths.V2K14GroupEvidence2063

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2056 : RowHistogram (V2K14MovingAffine16.part1[0]) := by
  let r := V2K14MovingAffine16.part1[0]
  let s := (LargeSpectra.data58.complete LargeSpectra.valid58 LargeSpectra.unique58)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2056.groups R2056.strict
  · rw [show r.sourceIndex = 2100 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2056.tape R2056.word (canonical_masks LargeSpectra.data58 LargeSpectra.valid58 LargeSpectra.unique58 LargeSpectra.Tape058.bits LargeSpectra.Tape058.valid) R2056.groups
      R2056.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2056.weights by decide +kernel]
        exact R2056.endpoints_ok) (sorted_of_strict _ R2056.strict)

theorem row2057 : RowHistogram (V2K14MovingAffine16.part1[1]) := by
  let r := V2K14MovingAffine16.part1[1]
  let s := (LargeSpectra.data58.complete LargeSpectra.valid58 LargeSpectra.unique58)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2057.groups R2057.strict
  · rw [show r.sourceIndex = 2101 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2057.tape R2057.word (canonical_masks LargeSpectra.data58 LargeSpectra.valid58 LargeSpectra.unique58 LargeSpectra.Tape058.bits LargeSpectra.Tape058.valid) R2057.groups
      R2057.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2057.weights by decide +kernel]
        exact R2057.endpoints_ok) (sorted_of_strict _ R2057.strict)

theorem row2058 : RowHistogram (V2K14MovingAffine16.part1[2]) := by
  let r := V2K14MovingAffine16.part1[2]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2058.groups R2058.strict
  · rw [show r.sourceIndex = 2102 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2058.tape R2058.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R2058.groups
      R2058.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2058.weights by decide +kernel]
        exact R2058.endpoints_ok) (sorted_of_strict _ R2058.strict)

theorem row2059 : RowHistogram (V2K14MovingAffine16.part1[3]) := by
  let r := V2K14MovingAffine16.part1[3]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2059.groups R2059.strict
  · rw [show r.sourceIndex = 2103 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2059.tape R2059.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2059.groups
      R2059.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2059.weights by decide +kernel]
        exact R2059.endpoints_ok) (sorted_of_strict _ R2059.strict)

theorem row2060 : RowHistogram (V2K14MovingAffine16.part1[4]) := by
  let r := V2K14MovingAffine16.part1[4]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2060.groups R2060.strict
  · rw [show r.sourceIndex = 2104 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2060.tape R2060.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2060.groups
      R2060.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2060.weights by decide +kernel]
        exact R2060.endpoints_ok) (sorted_of_strict _ R2060.strict)

theorem row2061 : RowHistogram (V2K14MovingAffine16.part1[5]) := by
  let r := V2K14MovingAffine16.part1[5]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2061.groups R2061.strict
  · rw [show r.sourceIndex = 2105 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2061.tape R2061.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2061.groups
      R2061.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2061.weights by decide +kernel]
        exact R2061.endpoints_ok) (sorted_of_strict _ R2061.strict)

theorem row2062 : RowHistogram (V2K14MovingAffine16.part1[6]) := by
  let r := V2K14MovingAffine16.part1[6]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2062.groups R2062.strict
  · rw [show r.sourceIndex = 2106 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2062.tape R2062.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2062.groups
      R2062.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2062.weights by decide +kernel]
        exact R2062.endpoints_ok) (sorted_of_strict _ R2062.strict)

theorem row2063 : RowHistogram (V2K14MovingAffine16.part1[7]) := by
  let r := V2K14MovingAffine16.part1[7]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2063.groups R2063.strict
  · rw [show r.sourceIndex = 2107 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2063.tape R2063.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2063.groups
      R2063.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2063.weights by decide +kernel]
        exact R2063.endpoints_ok) (sorted_of_strict _ R2063.strict)

theorem V2K14GroupRows257_covered : ∀ r ∈ V2K14MovingAffine16.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2056
  · exact row2057
  · exact row2058
  · exact row2059
  · exact row2060
  · exact row2061
  · exact row2062
  · exact row2063

end DistinctCycleLengths.V2K14Moving.GroupChecks
