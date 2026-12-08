module
public import DistinctCycleLengths.V2K14MovingAffine15
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1968
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence1969
public import DistinctCycleLengths.V2K14GroupEvidence1970
public import DistinctCycleLengths.V2K14GroupEvidence1971
public import DistinctCycleLengths.V2K14GroupEvidence1972
public import DistinctCycleLengths.V2K14GroupEvidence1973
public import DistinctCycleLengths.V2K14GroupEvidence1974
public import DistinctCycleLengths.V2K14GroupEvidence1975

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1968 : RowHistogram (V2K14MovingAffine15.part6[0]) := by
  let r := V2K14MovingAffine15.part6[0]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1968.groups R1968.strict
  · rw [show r.sourceIndex = 2012 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1968.tape R1968.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1968.groups
      R1968.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1968.weights by decide +kernel]
        exact R1968.endpoints_ok) (sorted_of_strict _ R1968.strict)

theorem row1969 : RowHistogram (V2K14MovingAffine15.part6[1]) := by
  let r := V2K14MovingAffine15.part6[1]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1969.groups R1969.strict
  · rw [show r.sourceIndex = 2013 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1969.tape R1969.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1969.groups
      R1969.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1969.weights by decide +kernel]
        exact R1969.endpoints_ok) (sorted_of_strict _ R1969.strict)

theorem row1970 : RowHistogram (V2K14MovingAffine15.part6[2]) := by
  let r := V2K14MovingAffine15.part6[2]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1970.groups R1970.strict
  · rw [show r.sourceIndex = 2014 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1970.tape R1970.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1970.groups
      R1970.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1970.weights by decide +kernel]
        exact R1970.endpoints_ok) (sorted_of_strict _ R1970.strict)

theorem row1971 : RowHistogram (V2K14MovingAffine15.part6[3]) := by
  let r := V2K14MovingAffine15.part6[3]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1971.groups R1971.strict
  · rw [show r.sourceIndex = 2015 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1971.tape R1971.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1971.groups
      R1971.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1971.weights by decide +kernel]
        exact R1971.endpoints_ok) (sorted_of_strict _ R1971.strict)

theorem row1972 : RowHistogram (V2K14MovingAffine15.part6[4]) := by
  let r := V2K14MovingAffine15.part6[4]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1972.groups R1972.strict
  · rw [show r.sourceIndex = 2016 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1972.tape R1972.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1972.groups
      R1972.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1972.weights by decide +kernel]
        exact R1972.endpoints_ok) (sorted_of_strict _ R1972.strict)

theorem row1973 : RowHistogram (V2K14MovingAffine15.part6[5]) := by
  let r := V2K14MovingAffine15.part6[5]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1973.groups R1973.strict
  · rw [show r.sourceIndex = 2017 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1973.tape R1973.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1973.groups
      R1973.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1973.weights by decide +kernel]
        exact R1973.endpoints_ok) (sorted_of_strict _ R1973.strict)

theorem row1974 : RowHistogram (V2K14MovingAffine15.part6[6]) := by
  let r := V2K14MovingAffine15.part6[6]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1974.groups R1974.strict
  · rw [show r.sourceIndex = 2018 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1974.tape R1974.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1974.groups
      R1974.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1974.weights by decide +kernel]
        exact R1974.endpoints_ok) (sorted_of_strict _ R1974.strict)

theorem row1975 : RowHistogram (V2K14MovingAffine15.part6[7]) := by
  let r := V2K14MovingAffine15.part6[7]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1975.groups R1975.strict
  · rw [show r.sourceIndex = 2019 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1975.tape R1975.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1975.groups
      R1975.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1975.weights by decide +kernel]
        exact R1975.endpoints_ok) (sorted_of_strict _ R1975.strict)

theorem V2K14GroupRows246_covered : ∀ r ∈ V2K14MovingAffine15.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1968
  · exact row1969
  · exact row1970
  · exact row1971
  · exact row1972
  · exact row1973
  · exact row1974
  · exact row1975

end DistinctCycleLengths.V2K14Moving.GroupChecks
