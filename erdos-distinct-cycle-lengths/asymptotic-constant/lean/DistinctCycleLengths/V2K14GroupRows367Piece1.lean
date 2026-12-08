module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2940
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence2941
public import DistinctCycleLengths.V2K14LargeTape188
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2942
public import DistinctCycleLengths.V2K14LargeTape179
public import DistinctCycleLengths.V2K14GroupEvidence2943
public import DistinctCycleLengths.V2K14LargeTape291
public import DistinctCycleLengths.V2K14GroupReport2943

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2940 : RowHistogram (V2K14MovingAffine22.part15[4]) := by
  let r := V2K14MovingAffine22.part15[4]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2940.groups R2940.strict
  · rw [show r.sourceIndex = 2984 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2940.tape R2940.word (explicit_masks _) R2940.groups
      R2940.marked (by
        rw [show 320/r.edgeDen = 4 by decide +kernel, show r.weights = R2940.weights by decide +kernel]
        exact R2940.endpoints_ok) (sorted_of_strict _ R2940.strict)

theorem row2941 : RowHistogram (V2K14MovingAffine22.part15[5]) := by
  let r := V2K14MovingAffine22.part15[5]
  let s := (LargeSpectra.data188.fromTape LargeSpectra.valid188 LargeSpectra.unique188 LargeSpectra.Tape188.bits LargeSpectra.Tape188.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data188.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2941.groups R2941.strict
  · rw [show r.sourceIndex = 2985 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2941.tape R2941.word (masks_on_tape LargeSpectra.data188 LargeSpectra.valid188 LargeSpectra.unique188 LargeSpectra.Tape188.bits LargeSpectra.Tape188.valid) R2941.groups
      R2941.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2941.weights by decide +kernel]
        exact R2941.endpoints_ok) (sorted_of_strict _ R2941.strict)

theorem row2942 : RowHistogram (V2K14MovingAffine22.part15[6]) := by
  let r := V2K14MovingAffine22.part15[6]
  let s := (LargeSpectra.data179.fromTape LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data179.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2942.groups R2942.strict
  · rw [show r.sourceIndex = 2986 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2942.tape R2942.word (masks_on_tape LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2942.groups
      R2942.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2942.weights by decide +kernel]
        exact R2942.endpoints_ok) (sorted_of_strict _ R2942.strict)

theorem row2943 : RowHistogram (V2K14MovingAffine22.part15[7]) := by
  let r := V2K14MovingAffine22.part15[7]
  let s := (LargeSpectra.data291.fromTape LargeSpectra.valid291 LargeSpectra.unique291 LargeSpectra.Tape291.bits LargeSpectra.Tape291.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data291.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2943.groups R2943.strict
  · rw [show r.sourceIndex = 2987 by decide +kernel]
    exact R2943.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2943.tape R2943.word (masks_on_tape LargeSpectra.data291 LargeSpectra.valid291 LargeSpectra.unique291 LargeSpectra.Tape291.bits LargeSpectra.Tape291.valid) R2943.groups
      R2943.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2943.weights by decide +kernel]
        exact R2943.endpoints_ok) (sorted_of_strict _ R2943.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
