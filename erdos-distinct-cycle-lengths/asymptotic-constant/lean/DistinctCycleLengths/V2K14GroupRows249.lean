module
public import DistinctCycleLengths.V2K14MovingAffine15
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1992
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence1993
public import DistinctCycleLengths.V2K14GroupEvidence1994
public import DistinctCycleLengths.V2K14GroupEvidence1995
public import DistinctCycleLengths.V2K14LargeTape213
public import DistinctCycleLengths.V2K14GroupEvidence1996
public import DistinctCycleLengths.V2K14GroupEvidence1997
public import DistinctCycleLengths.V2K14GroupEvidence1998
public import DistinctCycleLengths.V2K14GroupEvidence1999

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1992 : RowHistogram (V2K14MovingAffine15.part9[0]) := by
  let r := V2K14MovingAffine15.part9[0]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1992.groups R1992.strict
  · rw [show r.sourceIndex = 2036 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1992.tape R1992.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1992.groups
      R1992.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1992.weights by decide +kernel]
        exact R1992.endpoints_ok) (sorted_of_strict _ R1992.strict)

theorem row1993 : RowHistogram (V2K14MovingAffine15.part9[1]) := by
  let r := V2K14MovingAffine15.part9[1]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1993.groups R1993.strict
  · rw [show r.sourceIndex = 2037 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1993.tape R1993.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1993.groups
      R1993.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1993.weights by decide +kernel]
        exact R1993.endpoints_ok) (sorted_of_strict _ R1993.strict)

theorem row1994 : RowHistogram (V2K14MovingAffine15.part9[2]) := by
  let r := V2K14MovingAffine15.part9[2]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1994.groups R1994.strict
  · rw [show r.sourceIndex = 2038 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1994.tape R1994.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1994.groups
      R1994.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1994.weights by decide +kernel]
        exact R1994.endpoints_ok) (sorted_of_strict _ R1994.strict)

theorem row1995 : RowHistogram (V2K14MovingAffine15.part9[3]) := by
  let r := V2K14MovingAffine15.part9[3]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1995.groups R1995.strict
  · rw [show r.sourceIndex = 2039 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R1995.tape R1995.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R1995.groups
      R1995.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1995.weights by decide +kernel]
        exact R1995.endpoints_ok) (sorted_of_strict _ R1995.strict)

theorem row1996 : RowHistogram (V2K14MovingAffine15.part9[4]) := by
  let r := V2K14MovingAffine15.part9[4]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1996.groups R1996.strict
  · rw [show r.sourceIndex = 2040 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R1996.tape R1996.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R1996.groups
      R1996.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1996.weights by decide +kernel]
        exact R1996.endpoints_ok) (sorted_of_strict _ R1996.strict)

theorem row1997 : RowHistogram (V2K14MovingAffine15.part9[5]) := by
  let r := V2K14MovingAffine15.part9[5]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1997.groups R1997.strict
  · rw [show r.sourceIndex = 2041 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R1997.tape R1997.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R1997.groups
      R1997.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1997.weights by decide +kernel]
        exact R1997.endpoints_ok) (sorted_of_strict _ R1997.strict)

theorem row1998 : RowHistogram (V2K14MovingAffine15.part9[6]) := by
  let r := V2K14MovingAffine15.part9[6]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1998.groups R1998.strict
  · rw [show r.sourceIndex = 2042 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R1998.tape R1998.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R1998.groups
      R1998.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1998.weights by decide +kernel]
        exact R1998.endpoints_ok) (sorted_of_strict _ R1998.strict)

theorem row1999 : RowHistogram (V2K14MovingAffine15.part9[7]) := by
  let r := V2K14MovingAffine15.part9[7]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1999.groups R1999.strict
  · rw [show r.sourceIndex = 2043 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1999.tape R1999.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1999.groups
      R1999.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1999.weights by decide +kernel]
        exact R1999.endpoints_ok) (sorted_of_strict _ R1999.strict)

theorem V2K14GroupRows249_covered : ∀ r ∈ V2K14MovingAffine15.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1992
  · exact row1993
  · exact row1994
  · exact row1995
  · exact row1996
  · exact row1997
  · exact row1998
  · exact row1999

end DistinctCycleLengths.V2K14Moving.GroupChecks
