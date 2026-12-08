module
public import DistinctCycleLengths.V2K14MovingAffine15
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1952
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence1953
public import DistinctCycleLengths.V2K14GroupEvidence1954
public import DistinctCycleLengths.V2K14GroupEvidence1955
public import DistinctCycleLengths.V2K14GroupEvidence1956
public import DistinctCycleLengths.V2K14GroupEvidence1957
public import DistinctCycleLengths.V2K14GroupEvidence1958
public import DistinctCycleLengths.V2K14GroupEvidence1959

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1952 : RowHistogram (V2K14MovingAffine15.part4[0]) := by
  let r := V2K14MovingAffine15.part4[0]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1952.groups R1952.strict
  · rw [show r.sourceIndex = 1996 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1952.tape R1952.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1952.groups
      R1952.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1952.weights by decide +kernel]
        exact R1952.endpoints_ok) (sorted_of_strict _ R1952.strict)

theorem row1953 : RowHistogram (V2K14MovingAffine15.part4[1]) := by
  let r := V2K14MovingAffine15.part4[1]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1953.groups R1953.strict
  · rw [show r.sourceIndex = 1997 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1953.tape R1953.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1953.groups
      R1953.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1953.weights by decide +kernel]
        exact R1953.endpoints_ok) (sorted_of_strict _ R1953.strict)

theorem row1954 : RowHistogram (V2K14MovingAffine15.part4[2]) := by
  let r := V2K14MovingAffine15.part4[2]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1954.groups R1954.strict
  · rw [show r.sourceIndex = 1998 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1954.tape R1954.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1954.groups
      R1954.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1954.weights by decide +kernel]
        exact R1954.endpoints_ok) (sorted_of_strict _ R1954.strict)

theorem row1955 : RowHistogram (V2K14MovingAffine15.part4[3]) := by
  let r := V2K14MovingAffine15.part4[3]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1955.groups R1955.strict
  · rw [show r.sourceIndex = 1999 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1955.tape R1955.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1955.groups
      R1955.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1955.weights by decide +kernel]
        exact R1955.endpoints_ok) (sorted_of_strict _ R1955.strict)

theorem row1956 : RowHistogram (V2K14MovingAffine15.part4[4]) := by
  let r := V2K14MovingAffine15.part4[4]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1956.groups R1956.strict
  · rw [show r.sourceIndex = 2000 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1956.tape R1956.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1956.groups
      R1956.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1956.weights by decide +kernel]
        exact R1956.endpoints_ok) (sorted_of_strict _ R1956.strict)

theorem row1957 : RowHistogram (V2K14MovingAffine15.part4[5]) := by
  let r := V2K14MovingAffine15.part4[5]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1957.groups R1957.strict
  · rw [show r.sourceIndex = 2001 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1957.tape R1957.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1957.groups
      R1957.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1957.weights by decide +kernel]
        exact R1957.endpoints_ok) (sorted_of_strict _ R1957.strict)

theorem row1958 : RowHistogram (V2K14MovingAffine15.part4[6]) := by
  let r := V2K14MovingAffine15.part4[6]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1958.groups R1958.strict
  · rw [show r.sourceIndex = 2002 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1958.tape R1958.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1958.groups
      R1958.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1958.weights by decide +kernel]
        exact R1958.endpoints_ok) (sorted_of_strict _ R1958.strict)

theorem row1959 : RowHistogram (V2K14MovingAffine15.part4[7]) := by
  let r := V2K14MovingAffine15.part4[7]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1959.groups R1959.strict
  · rw [show r.sourceIndex = 2003 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1959.tape R1959.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1959.groups
      R1959.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1959.weights by decide +kernel]
        exact R1959.endpoints_ok) (sorted_of_strict _ R1959.strict)

theorem V2K14GroupRows244_covered : ∀ r ∈ V2K14MovingAffine15.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1952
  · exact row1953
  · exact row1954
  · exact row1955
  · exact row1956
  · exact row1957
  · exact row1958
  · exact row1959

end DistinctCycleLengths.V2K14Moving.GroupChecks
