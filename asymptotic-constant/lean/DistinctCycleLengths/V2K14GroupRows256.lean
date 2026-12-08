module
public import DistinctCycleLengths.V2K14MovingAffine16
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2048
public import DistinctCycleLengths.V2K14LargeTape004
public import DistinctCycleLengths.V2K14GroupEvidence2049
public import DistinctCycleLengths.V2K14LargeTape224
public import DistinctCycleLengths.V2K14GroupEvidence2050
public import DistinctCycleLengths.V2K14LargeTape058
public import DistinctCycleLengths.V2K14GroupEvidence2051
public import DistinctCycleLengths.V2K14GroupEvidence2052
public import DistinctCycleLengths.V2K14GroupEvidence2053
public import DistinctCycleLengths.V2K14GroupEvidence2054
public import DistinctCycleLengths.V2K14GroupEvidence2055

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2048 : RowHistogram (V2K14MovingAffine16.part0[0]) := by
  let r := V2K14MovingAffine16.part0[0]
  let s := (LargeSpectra.data4.complete LargeSpectra.valid4 LargeSpectra.unique4)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2048.groups R2048.strict
  · rw [show r.sourceIndex = 2092 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2048.tape R2048.word (canonical_masks LargeSpectra.data4 LargeSpectra.valid4 LargeSpectra.unique4 LargeSpectra.Tape004.bits LargeSpectra.Tape004.valid) R2048.groups
      R2048.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2048.weights by decide +kernel]
        exact R2048.endpoints_ok) (sorted_of_strict _ R2048.strict)

theorem row2049 : RowHistogram (V2K14MovingAffine16.part0[1]) := by
  let r := V2K14MovingAffine16.part0[1]
  let s := (LargeSpectra.data224.complete LargeSpectra.valid224 LargeSpectra.unique224)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2049.groups R2049.strict
  · rw [show r.sourceIndex = 2093 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2049.tape R2049.word (canonical_masks LargeSpectra.data224 LargeSpectra.valid224 LargeSpectra.unique224 LargeSpectra.Tape224.bits LargeSpectra.Tape224.valid) R2049.groups
      R2049.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2049.weights by decide +kernel]
        exact R2049.endpoints_ok) (sorted_of_strict _ R2049.strict)

theorem row2050 : RowHistogram (V2K14MovingAffine16.part0[2]) := by
  let r := V2K14MovingAffine16.part0[2]
  let s := (LargeSpectra.data58.complete LargeSpectra.valid58 LargeSpectra.unique58)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2050.groups R2050.strict
  · rw [show r.sourceIndex = 2094 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2050.tape R2050.word (canonical_masks LargeSpectra.data58 LargeSpectra.valid58 LargeSpectra.unique58 LargeSpectra.Tape058.bits LargeSpectra.Tape058.valid) R2050.groups
      R2050.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2050.weights by decide +kernel]
        exact R2050.endpoints_ok) (sorted_of_strict _ R2050.strict)

theorem row2051 : RowHistogram (V2K14MovingAffine16.part0[3]) := by
  let r := V2K14MovingAffine16.part0[3]
  let s := (LargeSpectra.data58.complete LargeSpectra.valid58 LargeSpectra.unique58)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2051.groups R2051.strict
  · rw [show r.sourceIndex = 2095 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2051.tape R2051.word (canonical_masks LargeSpectra.data58 LargeSpectra.valid58 LargeSpectra.unique58 LargeSpectra.Tape058.bits LargeSpectra.Tape058.valid) R2051.groups
      R2051.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2051.weights by decide +kernel]
        exact R2051.endpoints_ok) (sorted_of_strict _ R2051.strict)

theorem row2052 : RowHistogram (V2K14MovingAffine16.part0[4]) := by
  let r := V2K14MovingAffine16.part0[4]
  let s := (LargeSpectra.data58.complete LargeSpectra.valid58 LargeSpectra.unique58)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2052.groups R2052.strict
  · rw [show r.sourceIndex = 2096 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2052.tape R2052.word (canonical_masks LargeSpectra.data58 LargeSpectra.valid58 LargeSpectra.unique58 LargeSpectra.Tape058.bits LargeSpectra.Tape058.valid) R2052.groups
      R2052.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2052.weights by decide +kernel]
        exact R2052.endpoints_ok) (sorted_of_strict _ R2052.strict)

theorem row2053 : RowHistogram (V2K14MovingAffine16.part0[5]) := by
  let r := V2K14MovingAffine16.part0[5]
  let s := (LargeSpectra.data58.complete LargeSpectra.valid58 LargeSpectra.unique58)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2053.groups R2053.strict
  · rw [show r.sourceIndex = 2097 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2053.tape R2053.word (canonical_masks LargeSpectra.data58 LargeSpectra.valid58 LargeSpectra.unique58 LargeSpectra.Tape058.bits LargeSpectra.Tape058.valid) R2053.groups
      R2053.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2053.weights by decide +kernel]
        exact R2053.endpoints_ok) (sorted_of_strict _ R2053.strict)

theorem row2054 : RowHistogram (V2K14MovingAffine16.part0[6]) := by
  let r := V2K14MovingAffine16.part0[6]
  let s := (LargeSpectra.data58.complete LargeSpectra.valid58 LargeSpectra.unique58)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2054.groups R2054.strict
  · rw [show r.sourceIndex = 2098 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2054.tape R2054.word (canonical_masks LargeSpectra.data58 LargeSpectra.valid58 LargeSpectra.unique58 LargeSpectra.Tape058.bits LargeSpectra.Tape058.valid) R2054.groups
      R2054.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2054.weights by decide +kernel]
        exact R2054.endpoints_ok) (sorted_of_strict _ R2054.strict)

theorem row2055 : RowHistogram (V2K14MovingAffine16.part0[7]) := by
  let r := V2K14MovingAffine16.part0[7]
  let s := (LargeSpectra.data58.complete LargeSpectra.valid58 LargeSpectra.unique58)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2055.groups R2055.strict
  · rw [show r.sourceIndex = 2099 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2055.tape R2055.word (canonical_masks LargeSpectra.data58 LargeSpectra.valid58 LargeSpectra.unique58 LargeSpectra.Tape058.bits LargeSpectra.Tape058.valid) R2055.groups
      R2055.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2055.weights by decide +kernel]
        exact R2055.endpoints_ok) (sorted_of_strict _ R2055.strict)

theorem V2K14GroupRows256_covered : ∀ r ∈ V2K14MovingAffine16.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2048
  · exact row2049
  · exact row2050
  · exact row2051
  · exact row2052
  · exact row2053
  · exact row2054
  · exact row2055

end DistinctCycleLengths.V2K14Moving.GroupChecks
