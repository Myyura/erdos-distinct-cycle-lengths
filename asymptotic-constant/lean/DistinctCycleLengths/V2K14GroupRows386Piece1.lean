module
public import DistinctCycleLengths.V2K14MovingAffine24
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3092
public import DistinctCycleLengths.V2K14LargeTape103
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence3093
public import DistinctCycleLengths.V2K14GroupEvidence3094
public import DistinctCycleLengths.V2K14LargeTape104
public import DistinctCycleLengths.V2K14GroupEvidence3095
public import DistinctCycleLengths.V2K14LargeTape110

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3092 : RowHistogram (V2K14MovingAffine24.part2[4]) := by
  let r := V2K14MovingAffine24.part2[4]
  let s := (LargeSpectra.data103.fromTape LargeSpectra.valid103 LargeSpectra.unique103 LargeSpectra.Tape103.bits LargeSpectra.Tape103.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data103.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3092.groups R3092.strict
  · rw [show r.sourceIndex = 3136 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3092.tape R3092.word (masks_on_tape LargeSpectra.data103 LargeSpectra.valid103 LargeSpectra.unique103 LargeSpectra.Tape103.bits LargeSpectra.Tape103.valid) R3092.groups
      R3092.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3092.weights by decide +kernel]
        exact R3092.endpoints_ok) (sorted_of_strict _ R3092.strict)

theorem row3093 : RowHistogram (V2K14MovingAffine24.part2[5]) := by
  let r := V2K14MovingAffine24.part2[5]
  let s := (LargeSpectra.data103.fromTape LargeSpectra.valid103 LargeSpectra.unique103 LargeSpectra.Tape103.bits LargeSpectra.Tape103.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data103.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3093.groups R3093.strict
  · rw [show r.sourceIndex = 3137 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3093.tape R3093.word (masks_on_tape LargeSpectra.data103 LargeSpectra.valid103 LargeSpectra.unique103 LargeSpectra.Tape103.bits LargeSpectra.Tape103.valid) R3093.groups
      R3093.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3093.weights by decide +kernel]
        exact R3093.endpoints_ok) (sorted_of_strict _ R3093.strict)

theorem row3094 : RowHistogram (V2K14MovingAffine24.part2[6]) := by
  let r := V2K14MovingAffine24.part2[6]
  let s := (LargeSpectra.data104.fromTape LargeSpectra.valid104 LargeSpectra.unique104 LargeSpectra.Tape104.bits LargeSpectra.Tape104.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data104.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3094.groups R3094.strict
  · rw [show r.sourceIndex = 3138 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3094.tape R3094.word (masks_on_tape LargeSpectra.data104 LargeSpectra.valid104 LargeSpectra.unique104 LargeSpectra.Tape104.bits LargeSpectra.Tape104.valid) R3094.groups
      R3094.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3094.weights by decide +kernel]
        exact R3094.endpoints_ok) (sorted_of_strict _ R3094.strict)

theorem row3095 : RowHistogram (V2K14MovingAffine24.part2[7]) := by
  let r := V2K14MovingAffine24.part2[7]
  let s := (LargeSpectra.data110.fromTape LargeSpectra.valid110 LargeSpectra.unique110 LargeSpectra.Tape110.bits LargeSpectra.Tape110.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data110.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3095.groups R3095.strict
  · rw [show r.sourceIndex = 3139 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3095.tape R3095.word (masks_on_tape LargeSpectra.data110 LargeSpectra.valid110 LargeSpectra.unique110 LargeSpectra.Tape110.bits LargeSpectra.Tape110.valid) R3095.groups
      R3095.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3095.weights by decide +kernel]
        exact R3095.endpoints_ok) (sorted_of_strict _ R3095.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
