module
public import DistinctCycleLengths.V2K14MovingAffine24
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3084
public import DistinctCycleLengths.V2K14LargeTape104
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence3085
public import DistinctCycleLengths.V2K14GroupEvidence3086
public import DistinctCycleLengths.V2K14LargeTape107
public import DistinctCycleLengths.V2K14GroupEvidence3087
public import DistinctCycleLengths.V2K14LargeTape219
public import DistinctCycleLengths.V2K14GroupReport3087

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3084 : RowHistogram (V2K14MovingAffine24.part1[4]) := by
  let r := V2K14MovingAffine24.part1[4]
  let s := (LargeSpectra.data104.fromTape LargeSpectra.valid104 LargeSpectra.unique104 LargeSpectra.Tape104.bits LargeSpectra.Tape104.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data104.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3084.groups R3084.strict
  · rw [show r.sourceIndex = 3128 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3084.tape R3084.word (masks_on_tape LargeSpectra.data104 LargeSpectra.valid104 LargeSpectra.unique104 LargeSpectra.Tape104.bits LargeSpectra.Tape104.valid) R3084.groups
      R3084.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3084.weights by decide +kernel]
        exact R3084.endpoints_ok) (sorted_of_strict _ R3084.strict)

theorem row3085 : RowHistogram (V2K14MovingAffine24.part1[5]) := by
  let r := V2K14MovingAffine24.part1[5]
  let s := (LargeSpectra.data104.fromTape LargeSpectra.valid104 LargeSpectra.unique104 LargeSpectra.Tape104.bits LargeSpectra.Tape104.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data104.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3085.groups R3085.strict
  · rw [show r.sourceIndex = 3129 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3085.tape R3085.word (masks_on_tape LargeSpectra.data104 LargeSpectra.valid104 LargeSpectra.unique104 LargeSpectra.Tape104.bits LargeSpectra.Tape104.valid) R3085.groups
      R3085.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3085.weights by decide +kernel]
        exact R3085.endpoints_ok) (sorted_of_strict _ R3085.strict)

theorem row3086 : RowHistogram (V2K14MovingAffine24.part1[6]) := by
  let r := V2K14MovingAffine24.part1[6]
  let s := (LargeSpectra.data107.fromTape LargeSpectra.valid107 LargeSpectra.unique107 LargeSpectra.Tape107.bits LargeSpectra.Tape107.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data107.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3086.groups R3086.strict
  · rw [show r.sourceIndex = 3130 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3086.tape R3086.word (masks_on_tape LargeSpectra.data107 LargeSpectra.valid107 LargeSpectra.unique107 LargeSpectra.Tape107.bits LargeSpectra.Tape107.valid) R3086.groups
      R3086.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3086.weights by decide +kernel]
        exact R3086.endpoints_ok) (sorted_of_strict _ R3086.strict)

theorem row3087 : RowHistogram (V2K14MovingAffine24.part1[7]) := by
  let r := V2K14MovingAffine24.part1[7]
  let s := (LargeSpectra.data219.fromTape LargeSpectra.valid219 LargeSpectra.unique219 LargeSpectra.Tape219.bits LargeSpectra.Tape219.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data219.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3087.groups R3087.strict
  · rw [show r.sourceIndex = 3131 by decide +kernel]
    exact R3087.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R3087.tape R3087.word (masks_on_tape LargeSpectra.data219 LargeSpectra.valid219 LargeSpectra.unique219 LargeSpectra.Tape219.bits LargeSpectra.Tape219.valid) R3087.groups
      R3087.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3087.weights by decide +kernel]
        exact R3087.endpoints_ok) (sorted_of_strict _ R3087.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
