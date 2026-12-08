module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2932
public import DistinctCycleLengths.V2K14MidShape084
public import DistinctCycleLengths.V2K14GroupEvidence2933
public import DistinctCycleLengths.V2K14LargeTape179
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2934
public import DistinctCycleLengths.V2K14LargeTape222
public import DistinctCycleLengths.V2K14GroupReport2934
public import DistinctCycleLengths.V2K14GroupEvidence2935
public import DistinctCycleLengths.V2K14LargeTape143

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2932 : RowHistogram (V2K14MovingAffine22.part14[4]) := by
  let r := V2K14MovingAffine22.part14[4]
  let s := MidSpectra.shape84
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2932.groups R2932.strict
  · rw [show r.sourceIndex = 2976 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2932.tape R2932.word (explicit_masks _) R2932.groups
      R2932.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2932.weights by decide +kernel]
        exact R2932.endpoints_ok) (sorted_of_strict _ R2932.strict)

theorem row2933 : RowHistogram (V2K14MovingAffine22.part14[5]) := by
  let r := V2K14MovingAffine22.part14[5]
  let s := (LargeSpectra.data179.fromTape LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data179.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2933.groups R2933.strict
  · rw [show r.sourceIndex = 2977 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2933.tape R2933.word (masks_on_tape LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2933.groups
      R2933.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2933.weights by decide +kernel]
        exact R2933.endpoints_ok) (sorted_of_strict _ R2933.strict)

theorem row2934 : RowHistogram (V2K14MovingAffine22.part14[6]) := by
  let r := V2K14MovingAffine22.part14[6]
  let s := (LargeSpectra.data222.fromTape LargeSpectra.valid222 LargeSpectra.unique222 LargeSpectra.Tape222.bits LargeSpectra.Tape222.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data222.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2934.groups R2934.strict
  · rw [show r.sourceIndex = 2978 by decide +kernel]
    exact R2934.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2934.tape R2934.word (masks_on_tape LargeSpectra.data222 LargeSpectra.valid222 LargeSpectra.unique222 LargeSpectra.Tape222.bits LargeSpectra.Tape222.valid) R2934.groups
      R2934.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2934.weights by decide +kernel]
        exact R2934.endpoints_ok) (sorted_of_strict _ R2934.strict)

theorem row2935 : RowHistogram (V2K14MovingAffine22.part14[7]) := by
  let r := V2K14MovingAffine22.part14[7]
  let s := (LargeSpectra.data143.fromTape LargeSpectra.valid143 LargeSpectra.unique143 LargeSpectra.Tape143.bits LargeSpectra.Tape143.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data143.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2935.groups R2935.strict
  · rw [show r.sourceIndex = 2979 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2935.tape R2935.word (masks_on_tape LargeSpectra.data143 LargeSpectra.valid143 LargeSpectra.unique143 LargeSpectra.Tape143.bits LargeSpectra.Tape143.valid) R2935.groups
      R2935.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2935.weights by decide +kernel]
        exact R2935.endpoints_ok) (sorted_of_strict _ R2935.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
