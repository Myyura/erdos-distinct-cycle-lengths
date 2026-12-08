module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2984
public import DistinctCycleLengths.V2K14LargeTape319
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2984
public import DistinctCycleLengths.V2K14GroupEvidence2985
public import DistinctCycleLengths.V2K14LargeTape179
public import DistinctCycleLengths.V2K14GroupEvidence2986
public import DistinctCycleLengths.V2K14LargeTape030
public import DistinctCycleLengths.V2K14GroupEvidence2987
public import DistinctCycleLengths.V2K14MidShape076

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2984 : RowHistogram (V2K14MovingAffine23.part5[0]) := by
  let r := V2K14MovingAffine23.part5[0]
  let s := (LargeSpectra.data319.fromTape LargeSpectra.valid319 LargeSpectra.unique319 LargeSpectra.Tape319.bits LargeSpectra.Tape319.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data319.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2984.groups R2984.strict
  · rw [show r.sourceIndex = 3028 by decide +kernel]
    exact R2984.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2984.tape R2984.word (masks_on_tape LargeSpectra.data319 LargeSpectra.valid319 LargeSpectra.unique319 LargeSpectra.Tape319.bits LargeSpectra.Tape319.valid) R2984.groups
      R2984.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2984.weights by decide +kernel]
        exact R2984.endpoints_ok) (sorted_of_strict _ R2984.strict)

theorem row2985 : RowHistogram (V2K14MovingAffine23.part5[1]) := by
  let r := V2K14MovingAffine23.part5[1]
  let s := (LargeSpectra.data179.fromTape LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data179.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2985.groups R2985.strict
  · rw [show r.sourceIndex = 3029 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2985.tape R2985.word (masks_on_tape LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2985.groups
      R2985.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2985.weights by decide +kernel]
        exact R2985.endpoints_ok) (sorted_of_strict _ R2985.strict)

theorem row2986 : RowHistogram (V2K14MovingAffine23.part5[2]) := by
  let r := V2K14MovingAffine23.part5[2]
  let s := (LargeSpectra.data30.fromTape LargeSpectra.valid30 LargeSpectra.unique30 LargeSpectra.Tape030.bits LargeSpectra.Tape030.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data30.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2986.groups R2986.strict
  · rw [show r.sourceIndex = 3030 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2986.tape R2986.word (masks_on_tape LargeSpectra.data30 LargeSpectra.valid30 LargeSpectra.unique30 LargeSpectra.Tape030.bits LargeSpectra.Tape030.valid) R2986.groups
      R2986.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2986.weights by decide +kernel]
        exact R2986.endpoints_ok) (sorted_of_strict _ R2986.strict)

theorem row2987 : RowHistogram (V2K14MovingAffine23.part5[3]) := by
  let r := V2K14MovingAffine23.part5[3]
  let s := MidSpectra.shape76
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2987.groups R2987.strict
  · rw [show r.sourceIndex = 3031 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 194 R2987.tape R2987.word (explicit_masks _) R2987.groups
      R2987.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2987.weights by decide +kernel]
        exact R2987.endpoints_ok) (sorted_of_strict _ R2987.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
