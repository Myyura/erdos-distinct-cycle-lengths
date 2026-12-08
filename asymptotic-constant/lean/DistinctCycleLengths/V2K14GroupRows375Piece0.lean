module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3000
public import DistinctCycleLengths.V2K14LargeTape114
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence3001
public import DistinctCycleLengths.V2K14LargeTape146
public import DistinctCycleLengths.V2K14GroupEvidence3002
public import DistinctCycleLengths.V2K14LargeTape158
public import DistinctCycleLengths.V2K14GroupEvidence3003
public import DistinctCycleLengths.V2K14LargeTape175

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3000 : RowHistogram (V2K14MovingAffine23.part7[0]) := by
  let r := V2K14MovingAffine23.part7[0]
  let s := (LargeSpectra.data114.fromTape LargeSpectra.valid114 LargeSpectra.unique114 LargeSpectra.Tape114.bits LargeSpectra.Tape114.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data114.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3000.groups R3000.strict
  · rw [show r.sourceIndex = 3044 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3000.tape R3000.word (masks_on_tape LargeSpectra.data114 LargeSpectra.valid114 LargeSpectra.unique114 LargeSpectra.Tape114.bits LargeSpectra.Tape114.valid) R3000.groups
      R3000.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3000.weights by decide +kernel]
        exact R3000.endpoints_ok) (sorted_of_strict _ R3000.strict)

theorem row3001 : RowHistogram (V2K14MovingAffine23.part7[1]) := by
  let r := V2K14MovingAffine23.part7[1]
  let s := (LargeSpectra.data146.fromTape LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data146.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3001.groups R3001.strict
  · rw [show r.sourceIndex = 3045 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3001.tape R3001.word (masks_on_tape LargeSpectra.data146 LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid) R3001.groups
      R3001.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3001.weights by decide +kernel]
        exact R3001.endpoints_ok) (sorted_of_strict _ R3001.strict)

theorem row3002 : RowHistogram (V2K14MovingAffine23.part7[2]) := by
  let r := V2K14MovingAffine23.part7[2]
  let s := (LargeSpectra.data158.fromTape LargeSpectra.valid158 LargeSpectra.unique158 LargeSpectra.Tape158.bits LargeSpectra.Tape158.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data158.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3002.groups R3002.strict
  · rw [show r.sourceIndex = 3046 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3002.tape R3002.word (masks_on_tape LargeSpectra.data158 LargeSpectra.valid158 LargeSpectra.unique158 LargeSpectra.Tape158.bits LargeSpectra.Tape158.valid) R3002.groups
      R3002.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3002.weights by decide +kernel]
        exact R3002.endpoints_ok) (sorted_of_strict _ R3002.strict)

theorem row3003 : RowHistogram (V2K14MovingAffine23.part7[3]) := by
  let r := V2K14MovingAffine23.part7[3]
  let s := (LargeSpectra.data175.fromTape LargeSpectra.valid175 LargeSpectra.unique175 LargeSpectra.Tape175.bits LargeSpectra.Tape175.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data175.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3003.groups R3003.strict
  · rw [show r.sourceIndex = 3047 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3003.tape R3003.word (masks_on_tape LargeSpectra.data175 LargeSpectra.valid175 LargeSpectra.unique175 LargeSpectra.Tape175.bits LargeSpectra.Tape175.valid) R3003.groups
      R3003.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3003.weights by decide +kernel]
        exact R3003.endpoints_ok) (sorted_of_strict _ R3003.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
