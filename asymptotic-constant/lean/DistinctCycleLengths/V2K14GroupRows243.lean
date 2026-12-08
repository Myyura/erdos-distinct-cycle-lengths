module
public import DistinctCycleLengths.V2K14MovingAffine15
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1944
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence1945
public import DistinctCycleLengths.V2K14GroupEvidence1946
public import DistinctCycleLengths.V2K14GroupEvidence1947
public import DistinctCycleLengths.V2K14GroupEvidence1948
public import DistinctCycleLengths.V2K14GroupEvidence1949
public import DistinctCycleLengths.V2K14GroupEvidence1950
public import DistinctCycleLengths.V2K14GroupEvidence1951

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1944 : RowHistogram (V2K14MovingAffine15.part3[0]) := by
  let r := V2K14MovingAffine15.part3[0]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1944.groups R1944.strict
  · rw [show r.sourceIndex = 1988 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1944.tape R1944.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1944.groups
      R1944.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1944.weights by decide +kernel]
        exact R1944.endpoints_ok) (sorted_of_strict _ R1944.strict)

theorem row1945 : RowHistogram (V2K14MovingAffine15.part3[1]) := by
  let r := V2K14MovingAffine15.part3[1]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1945.groups R1945.strict
  · rw [show r.sourceIndex = 1989 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1945.tape R1945.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1945.groups
      R1945.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1945.weights by decide +kernel]
        exact R1945.endpoints_ok) (sorted_of_strict _ R1945.strict)

theorem row1946 : RowHistogram (V2K14MovingAffine15.part3[2]) := by
  let r := V2K14MovingAffine15.part3[2]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1946.groups R1946.strict
  · rw [show r.sourceIndex = 1990 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1946.tape R1946.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1946.groups
      R1946.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1946.weights by decide +kernel]
        exact R1946.endpoints_ok) (sorted_of_strict _ R1946.strict)

theorem row1947 : RowHistogram (V2K14MovingAffine15.part3[3]) := by
  let r := V2K14MovingAffine15.part3[3]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1947.groups R1947.strict
  · rw [show r.sourceIndex = 1991 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1947.tape R1947.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1947.groups
      R1947.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1947.weights by decide +kernel]
        exact R1947.endpoints_ok) (sorted_of_strict _ R1947.strict)

theorem row1948 : RowHistogram (V2K14MovingAffine15.part3[4]) := by
  let r := V2K14MovingAffine15.part3[4]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1948.groups R1948.strict
  · rw [show r.sourceIndex = 1992 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1948.tape R1948.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1948.groups
      R1948.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1948.weights by decide +kernel]
        exact R1948.endpoints_ok) (sorted_of_strict _ R1948.strict)

theorem row1949 : RowHistogram (V2K14MovingAffine15.part3[5]) := by
  let r := V2K14MovingAffine15.part3[5]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1949.groups R1949.strict
  · rw [show r.sourceIndex = 1993 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1949.tape R1949.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1949.groups
      R1949.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1949.weights by decide +kernel]
        exact R1949.endpoints_ok) (sorted_of_strict _ R1949.strict)

theorem row1950 : RowHistogram (V2K14MovingAffine15.part3[6]) := by
  let r := V2K14MovingAffine15.part3[6]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1950.groups R1950.strict
  · rw [show r.sourceIndex = 1994 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1950.tape R1950.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1950.groups
      R1950.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1950.weights by decide +kernel]
        exact R1950.endpoints_ok) (sorted_of_strict _ R1950.strict)

theorem row1951 : RowHistogram (V2K14MovingAffine15.part3[7]) := by
  let r := V2K14MovingAffine15.part3[7]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1951.groups R1951.strict
  · rw [show r.sourceIndex = 1995 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R1951.tape R1951.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R1951.groups
      R1951.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1951.weights by decide +kernel]
        exact R1951.endpoints_ok) (sorted_of_strict _ R1951.strict)

theorem V2K14GroupRows243_covered : ∀ r ∈ V2K14MovingAffine15.part3, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1944
  · exact row1945
  · exact row1946
  · exact row1947
  · exact row1948
  · exact row1949
  · exact row1950
  · exact row1951

end DistinctCycleLengths.V2K14Moving.GroupChecks
