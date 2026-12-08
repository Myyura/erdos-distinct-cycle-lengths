module
public import DistinctCycleLengths.V2K14MovingAffine15
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1960
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence1961
public import DistinctCycleLengths.V2K14GroupEvidence1962
public import DistinctCycleLengths.V2K14GroupEvidence1963
public import DistinctCycleLengths.V2K14GroupEvidence1964
public import DistinctCycleLengths.V2K14GroupEvidence1965
public import DistinctCycleLengths.V2K14GroupEvidence1966
public import DistinctCycleLengths.V2K14GroupEvidence1967

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1960 : RowHistogram (V2K14MovingAffine15.part5[0]) := by
  let r := V2K14MovingAffine15.part5[0]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1960.groups R1960.strict
  · rw [show r.sourceIndex = 2004 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1960.tape R1960.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1960.groups
      R1960.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1960.weights by decide +kernel]
        exact R1960.endpoints_ok) (sorted_of_strict _ R1960.strict)

theorem row1961 : RowHistogram (V2K14MovingAffine15.part5[1]) := by
  let r := V2K14MovingAffine15.part5[1]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1961.groups R1961.strict
  · rw [show r.sourceIndex = 2005 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1961.tape R1961.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1961.groups
      R1961.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1961.weights by decide +kernel]
        exact R1961.endpoints_ok) (sorted_of_strict _ R1961.strict)

theorem row1962 : RowHistogram (V2K14MovingAffine15.part5[2]) := by
  let r := V2K14MovingAffine15.part5[2]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1962.groups R1962.strict
  · rw [show r.sourceIndex = 2006 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1962.tape R1962.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1962.groups
      R1962.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1962.weights by decide +kernel]
        exact R1962.endpoints_ok) (sorted_of_strict _ R1962.strict)

theorem row1963 : RowHistogram (V2K14MovingAffine15.part5[3]) := by
  let r := V2K14MovingAffine15.part5[3]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1963.groups R1963.strict
  · rw [show r.sourceIndex = 2007 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1963.tape R1963.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1963.groups
      R1963.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1963.weights by decide +kernel]
        exact R1963.endpoints_ok) (sorted_of_strict _ R1963.strict)

theorem row1964 : RowHistogram (V2K14MovingAffine15.part5[4]) := by
  let r := V2K14MovingAffine15.part5[4]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1964.groups R1964.strict
  · rw [show r.sourceIndex = 2008 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1964.tape R1964.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1964.groups
      R1964.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1964.weights by decide +kernel]
        exact R1964.endpoints_ok) (sorted_of_strict _ R1964.strict)

theorem row1965 : RowHistogram (V2K14MovingAffine15.part5[5]) := by
  let r := V2K14MovingAffine15.part5[5]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1965.groups R1965.strict
  · rw [show r.sourceIndex = 2009 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1965.tape R1965.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1965.groups
      R1965.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1965.weights by decide +kernel]
        exact R1965.endpoints_ok) (sorted_of_strict _ R1965.strict)

theorem row1966 : RowHistogram (V2K14MovingAffine15.part5[6]) := by
  let r := V2K14MovingAffine15.part5[6]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1966.groups R1966.strict
  · rw [show r.sourceIndex = 2010 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1966.tape R1966.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1966.groups
      R1966.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1966.weights by decide +kernel]
        exact R1966.endpoints_ok) (sorted_of_strict _ R1966.strict)

theorem row1967 : RowHistogram (V2K14MovingAffine15.part5[7]) := by
  let r := V2K14MovingAffine15.part5[7]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1967.groups R1967.strict
  · rw [show r.sourceIndex = 2011 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1967.tape R1967.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1967.groups
      R1967.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1967.weights by decide +kernel]
        exact R1967.endpoints_ok) (sorted_of_strict _ R1967.strict)

theorem V2K14GroupRows245_covered : ∀ r ∈ V2K14MovingAffine15.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1960
  · exact row1961
  · exact row1962
  · exact row1963
  · exact row1964
  · exact row1965
  · exact row1966
  · exact row1967

end DistinctCycleLengths.V2K14Moving.GroupChecks
