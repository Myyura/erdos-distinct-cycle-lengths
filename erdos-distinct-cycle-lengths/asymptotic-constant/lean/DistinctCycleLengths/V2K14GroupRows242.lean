module
public import DistinctCycleLengths.V2K14MovingAffine15
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1936
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence1937
public import DistinctCycleLengths.V2K14GroupEvidence1938
public import DistinctCycleLengths.V2K14GroupEvidence1939
public import DistinctCycleLengths.V2K14GroupEvidence1940
public import DistinctCycleLengths.V2K14GroupEvidence1941
public import DistinctCycleLengths.V2K14GroupEvidence1942
public import DistinctCycleLengths.V2K14GroupEvidence1943

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1936 : RowHistogram (V2K14MovingAffine15.part2[0]) := by
  let r := V2K14MovingAffine15.part2[0]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1936.groups R1936.strict
  · rw [show r.sourceIndex = 1980 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1936.tape R1936.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1936.groups
      R1936.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1936.weights by decide +kernel]
        exact R1936.endpoints_ok) (sorted_of_strict _ R1936.strict)

theorem row1937 : RowHistogram (V2K14MovingAffine15.part2[1]) := by
  let r := V2K14MovingAffine15.part2[1]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1937.groups R1937.strict
  · rw [show r.sourceIndex = 1981 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1937.tape R1937.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1937.groups
      R1937.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1937.weights by decide +kernel]
        exact R1937.endpoints_ok) (sorted_of_strict _ R1937.strict)

theorem row1938 : RowHistogram (V2K14MovingAffine15.part2[2]) := by
  let r := V2K14MovingAffine15.part2[2]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1938.groups R1938.strict
  · rw [show r.sourceIndex = 1982 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1938.tape R1938.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1938.groups
      R1938.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1938.weights by decide +kernel]
        exact R1938.endpoints_ok) (sorted_of_strict _ R1938.strict)

theorem row1939 : RowHistogram (V2K14MovingAffine15.part2[3]) := by
  let r := V2K14MovingAffine15.part2[3]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1939.groups R1939.strict
  · rw [show r.sourceIndex = 1983 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1939.tape R1939.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1939.groups
      R1939.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1939.weights by decide +kernel]
        exact R1939.endpoints_ok) (sorted_of_strict _ R1939.strict)

theorem row1940 : RowHistogram (V2K14MovingAffine15.part2[4]) := by
  let r := V2K14MovingAffine15.part2[4]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1940.groups R1940.strict
  · rw [show r.sourceIndex = 1984 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1940.tape R1940.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1940.groups
      R1940.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1940.weights by decide +kernel]
        exact R1940.endpoints_ok) (sorted_of_strict _ R1940.strict)

theorem row1941 : RowHistogram (V2K14MovingAffine15.part2[5]) := by
  let r := V2K14MovingAffine15.part2[5]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1941.groups R1941.strict
  · rw [show r.sourceIndex = 1985 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1941.tape R1941.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1941.groups
      R1941.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1941.weights by decide +kernel]
        exact R1941.endpoints_ok) (sorted_of_strict _ R1941.strict)

theorem row1942 : RowHistogram (V2K14MovingAffine15.part2[6]) := by
  let r := V2K14MovingAffine15.part2[6]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1942.groups R1942.strict
  · rw [show r.sourceIndex = 1986 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1942.tape R1942.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1942.groups
      R1942.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1942.weights by decide +kernel]
        exact R1942.endpoints_ok) (sorted_of_strict _ R1942.strict)

theorem row1943 : RowHistogram (V2K14MovingAffine15.part2[7]) := by
  let r := V2K14MovingAffine15.part2[7]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1943.groups R1943.strict
  · rw [show r.sourceIndex = 1987 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1943.tape R1943.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1943.groups
      R1943.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1943.weights by decide +kernel]
        exact R1943.endpoints_ok) (sorted_of_strict _ R1943.strict)

theorem V2K14GroupRows242_covered : ∀ r ∈ V2K14MovingAffine15.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1936
  · exact row1937
  · exact row1938
  · exact row1939
  · exact row1940
  · exact row1941
  · exact row1942
  · exact row1943

end DistinctCycleLengths.V2K14Moving.GroupChecks
