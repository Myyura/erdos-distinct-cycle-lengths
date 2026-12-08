module
public import DistinctCycleLengths.V2K14MovingAffine24
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3088
public import DistinctCycleLengths.V2K14LargeTape219
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport3088
public import DistinctCycleLengths.V2K14GroupEvidence3089
public import DistinctCycleLengths.V2K14LargeTape108
public import DistinctCycleLengths.V2K14GroupEvidence3090
public import DistinctCycleLengths.V2K14LargeTape217
public import DistinctCycleLengths.V2K14GroupReport3090
public import DistinctCycleLengths.V2K14GroupEvidence3091
public import DistinctCycleLengths.V2K14GroupReport3091

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3088 : RowHistogram (V2K14MovingAffine24.part2[0]) := by
  let r := V2K14MovingAffine24.part2[0]
  let s := (LargeSpectra.data219.fromTape LargeSpectra.valid219 LargeSpectra.unique219 LargeSpectra.Tape219.bits LargeSpectra.Tape219.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data219.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3088.groups R3088.strict
  · rw [show r.sourceIndex = 3132 by decide +kernel]
    exact R3088.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R3088.tape R3088.word (masks_on_tape LargeSpectra.data219 LargeSpectra.valid219 LargeSpectra.unique219 LargeSpectra.Tape219.bits LargeSpectra.Tape219.valid) R3088.groups
      R3088.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3088.weights by decide +kernel]
        exact R3088.endpoints_ok) (sorted_of_strict _ R3088.strict)

theorem row3089 : RowHistogram (V2K14MovingAffine24.part2[1]) := by
  let r := V2K14MovingAffine24.part2[1]
  let s := (LargeSpectra.data108.fromTape LargeSpectra.valid108 LargeSpectra.unique108 LargeSpectra.Tape108.bits LargeSpectra.Tape108.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data108.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3089.groups R3089.strict
  · rw [show r.sourceIndex = 3133 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3089.tape R3089.word (masks_on_tape LargeSpectra.data108 LargeSpectra.valid108 LargeSpectra.unique108 LargeSpectra.Tape108.bits LargeSpectra.Tape108.valid) R3089.groups
      R3089.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3089.weights by decide +kernel]
        exact R3089.endpoints_ok) (sorted_of_strict _ R3089.strict)

theorem row3090 : RowHistogram (V2K14MovingAffine24.part2[2]) := by
  let r := V2K14MovingAffine24.part2[2]
  let s := (LargeSpectra.data217.fromTape LargeSpectra.valid217 LargeSpectra.unique217 LargeSpectra.Tape217.bits LargeSpectra.Tape217.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data217.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3090.groups R3090.strict
  · rw [show r.sourceIndex = 3134 by decide +kernel]
    exact R3090.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R3090.tape R3090.word (masks_on_tape LargeSpectra.data217 LargeSpectra.valid217 LargeSpectra.unique217 LargeSpectra.Tape217.bits LargeSpectra.Tape217.valid) R3090.groups
      R3090.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3090.weights by decide +kernel]
        exact R3090.endpoints_ok) (sorted_of_strict _ R3090.strict)

theorem row3091 : RowHistogram (V2K14MovingAffine24.part2[3]) := by
  let r := V2K14MovingAffine24.part2[3]
  let s := (LargeSpectra.data219.fromTape LargeSpectra.valid219 LargeSpectra.unique219 LargeSpectra.Tape219.bits LargeSpectra.Tape219.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data219.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3091.groups R3091.strict
  · rw [show r.sourceIndex = 3135 by decide +kernel]
    exact R3091.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R3091.tape R3091.word (masks_on_tape LargeSpectra.data219 LargeSpectra.valid219 LargeSpectra.unique219 LargeSpectra.Tape219.bits LargeSpectra.Tape219.valid) R3091.groups
      R3091.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3091.weights by decide +kernel]
        exact R3091.endpoints_ok) (sorted_of_strict _ R3091.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
