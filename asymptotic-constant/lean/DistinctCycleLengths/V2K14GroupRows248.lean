module
public import DistinctCycleLengths.V2K14MovingAffine15
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1984
public import DistinctCycleLengths.V2K14LargeTape213
public import DistinctCycleLengths.V2K14GroupEvidence1985
public import DistinctCycleLengths.V2K14GroupEvidence1986
public import DistinctCycleLengths.V2K14GroupEvidence1987
public import DistinctCycleLengths.V2K14GroupEvidence1988
public import DistinctCycleLengths.V2K14GroupEvidence1989
public import DistinctCycleLengths.V2K14GroupEvidence1990
public import DistinctCycleLengths.V2K14GroupEvidence1991

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1984 : RowHistogram (V2K14MovingAffine15.part8[0]) := by
  let r := V2K14MovingAffine15.part8[0]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1984.groups R1984.strict
  · rw [show r.sourceIndex = 2028 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R1984.tape R1984.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R1984.groups
      R1984.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1984.weights by decide +kernel]
        exact R1984.endpoints_ok) (sorted_of_strict _ R1984.strict)

theorem row1985 : RowHistogram (V2K14MovingAffine15.part8[1]) := by
  let r := V2K14MovingAffine15.part8[1]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1985.groups R1985.strict
  · rw [show r.sourceIndex = 2029 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R1985.tape R1985.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R1985.groups
      R1985.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1985.weights by decide +kernel]
        exact R1985.endpoints_ok) (sorted_of_strict _ R1985.strict)

theorem row1986 : RowHistogram (V2K14MovingAffine15.part8[2]) := by
  let r := V2K14MovingAffine15.part8[2]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1986.groups R1986.strict
  · rw [show r.sourceIndex = 2030 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R1986.tape R1986.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R1986.groups
      R1986.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1986.weights by decide +kernel]
        exact R1986.endpoints_ok) (sorted_of_strict _ R1986.strict)

theorem row1987 : RowHistogram (V2K14MovingAffine15.part8[3]) := by
  let r := V2K14MovingAffine15.part8[3]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1987.groups R1987.strict
  · rw [show r.sourceIndex = 2031 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R1987.tape R1987.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R1987.groups
      R1987.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1987.weights by decide +kernel]
        exact R1987.endpoints_ok) (sorted_of_strict _ R1987.strict)

theorem row1988 : RowHistogram (V2K14MovingAffine15.part8[4]) := by
  let r := V2K14MovingAffine15.part8[4]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1988.groups R1988.strict
  · rw [show r.sourceIndex = 2032 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R1988.tape R1988.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R1988.groups
      R1988.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1988.weights by decide +kernel]
        exact R1988.endpoints_ok) (sorted_of_strict _ R1988.strict)

theorem row1989 : RowHistogram (V2K14MovingAffine15.part8[5]) := by
  let r := V2K14MovingAffine15.part8[5]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1989.groups R1989.strict
  · rw [show r.sourceIndex = 2033 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R1989.tape R1989.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R1989.groups
      R1989.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1989.weights by decide +kernel]
        exact R1989.endpoints_ok) (sorted_of_strict _ R1989.strict)

theorem row1990 : RowHistogram (V2K14MovingAffine15.part8[6]) := by
  let r := V2K14MovingAffine15.part8[6]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1990.groups R1990.strict
  · rw [show r.sourceIndex = 2034 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R1990.tape R1990.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R1990.groups
      R1990.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1990.weights by decide +kernel]
        exact R1990.endpoints_ok) (sorted_of_strict _ R1990.strict)

theorem row1991 : RowHistogram (V2K14MovingAffine15.part8[7]) := by
  let r := V2K14MovingAffine15.part8[7]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1991.groups R1991.strict
  · rw [show r.sourceIndex = 2035 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R1991.tape R1991.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R1991.groups
      R1991.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1991.weights by decide +kernel]
        exact R1991.endpoints_ok) (sorted_of_strict _ R1991.strict)

theorem V2K14GroupRows248_covered : ∀ r ∈ V2K14MovingAffine15.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1984
  · exact row1985
  · exact row1986
  · exact row1987
  · exact row1988
  · exact row1989
  · exact row1990
  · exact row1991

end DistinctCycleLengths.V2K14Moving.GroupChecks
