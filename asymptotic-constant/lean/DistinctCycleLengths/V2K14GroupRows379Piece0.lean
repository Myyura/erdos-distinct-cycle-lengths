module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3032
public import DistinctCycleLengths.V2K14LargeTape011
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence3033
public import DistinctCycleLengths.V2K14LargeTape136
public import DistinctCycleLengths.V2K14GroupEvidence3034
public import DistinctCycleLengths.V2K14LargeTape066
public import DistinctCycleLengths.V2K14GroupEvidence3035
public import DistinctCycleLengths.V2K14LargeTape352
public import DistinctCycleLengths.V2K14GroupReport3035

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3032 : RowHistogram (V2K14MovingAffine23.part11[0]) := by
  let r := V2K14MovingAffine23.part11[0]
  let s := (LargeSpectra.data11.fromTape LargeSpectra.valid11 LargeSpectra.unique11 LargeSpectra.Tape011.bits LargeSpectra.Tape011.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data11.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3032.groups R3032.strict
  · rw [show r.sourceIndex = 3076 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R3032.tape R3032.word (masks_on_tape LargeSpectra.data11 LargeSpectra.valid11 LargeSpectra.unique11 LargeSpectra.Tape011.bits LargeSpectra.Tape011.valid) R3032.groups
      R3032.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3032.weights by decide +kernel]
        exact R3032.endpoints_ok) (sorted_of_strict _ R3032.strict)

theorem row3033 : RowHistogram (V2K14MovingAffine23.part11[1]) := by
  let r := V2K14MovingAffine23.part11[1]
  let s := (LargeSpectra.data136.fromTape LargeSpectra.valid136 LargeSpectra.unique136 LargeSpectra.Tape136.bits LargeSpectra.Tape136.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data136.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3033.groups R3033.strict
  · rw [show r.sourceIndex = 3077 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3033.tape R3033.word (masks_on_tape LargeSpectra.data136 LargeSpectra.valid136 LargeSpectra.unique136 LargeSpectra.Tape136.bits LargeSpectra.Tape136.valid) R3033.groups
      R3033.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3033.weights by decide +kernel]
        exact R3033.endpoints_ok) (sorted_of_strict _ R3033.strict)

theorem row3034 : RowHistogram (V2K14MovingAffine23.part11[2]) := by
  let r := V2K14MovingAffine23.part11[2]
  let s := (LargeSpectra.data66.fromTape LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data66.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3034.groups R3034.strict
  · rw [show r.sourceIndex = 3078 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R3034.tape R3034.word (masks_on_tape LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R3034.groups
      R3034.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3034.weights by decide +kernel]
        exact R3034.endpoints_ok) (sorted_of_strict _ R3034.strict)

theorem row3035 : RowHistogram (V2K14MovingAffine23.part11[3]) := by
  let r := V2K14MovingAffine23.part11[3]
  let s := (LargeSpectra.data352.fromTape LargeSpectra.valid352 LargeSpectra.unique352 LargeSpectra.Tape352.bits LargeSpectra.Tape352.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data352.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3035.groups R3035.strict
  · rw [show r.sourceIndex = 3079 by decide +kernel]
    exact R3035.catalogue_report
  · exact physical_grouped r s.data.masks 8192 R3035.tape R3035.word (masks_on_tape LargeSpectra.data352 LargeSpectra.valid352 LargeSpectra.unique352 LargeSpectra.Tape352.bits LargeSpectra.Tape352.valid) R3035.groups
      R3035.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3035.weights by decide +kernel]
        exact R3035.endpoints_ok) (sorted_of_strict _ R3035.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
