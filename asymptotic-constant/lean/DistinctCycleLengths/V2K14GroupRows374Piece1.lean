module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2996
public import DistinctCycleLengths.V2K14MidShape000
public import DistinctCycleLengths.V2K14GroupEvidence2997
public import DistinctCycleLengths.V2K14LargeTape278
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2997
public import DistinctCycleLengths.V2K14GroupEvidence2998
public import DistinctCycleLengths.V2K14LargeTape022
public import DistinctCycleLengths.V2K14GroupEvidence2999
public import DistinctCycleLengths.V2K14LargeTape146

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2996 : RowHistogram (V2K14MovingAffine23.part6[4]) := by
  let r := V2K14MovingAffine23.part6[4]
  let s := MidSpectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2996.groups R2996.strict
  · rw [show r.sourceIndex = 3040 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2996.tape R2996.word (explicit_masks _) R2996.groups
      R2996.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2996.weights by decide +kernel]
        exact R2996.endpoints_ok) (sorted_of_strict _ R2996.strict)

theorem row2997 : RowHistogram (V2K14MovingAffine23.part6[5]) := by
  let r := V2K14MovingAffine23.part6[5]
  let s := (LargeSpectra.data278.fromTape LargeSpectra.valid278 LargeSpectra.unique278 LargeSpectra.Tape278.bits LargeSpectra.Tape278.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data278.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2997.groups R2997.strict
  · rw [show r.sourceIndex = 3041 by decide +kernel]
    exact R2997.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2997.tape R2997.word (masks_on_tape LargeSpectra.data278 LargeSpectra.valid278 LargeSpectra.unique278 LargeSpectra.Tape278.bits LargeSpectra.Tape278.valid) R2997.groups
      R2997.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2997.weights by decide +kernel]
        exact R2997.endpoints_ok) (sorted_of_strict _ R2997.strict)

theorem row2998 : RowHistogram (V2K14MovingAffine23.part6[6]) := by
  let r := V2K14MovingAffine23.part6[6]
  let s := (LargeSpectra.data22.fromTape LargeSpectra.valid22 LargeSpectra.unique22 LargeSpectra.Tape022.bits LargeSpectra.Tape022.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data22.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2998.groups R2998.strict
  · rw [show r.sourceIndex = 3042 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2998.tape R2998.word (masks_on_tape LargeSpectra.data22 LargeSpectra.valid22 LargeSpectra.unique22 LargeSpectra.Tape022.bits LargeSpectra.Tape022.valid) R2998.groups
      R2998.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2998.weights by decide +kernel]
        exact R2998.endpoints_ok) (sorted_of_strict _ R2998.strict)

theorem row2999 : RowHistogram (V2K14MovingAffine23.part6[7]) := by
  let r := V2K14MovingAffine23.part6[7]
  let s := (LargeSpectra.data146.fromTape LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data146.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2999.groups R2999.strict
  · rw [show r.sourceIndex = 3043 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2999.tape R2999.word (masks_on_tape LargeSpectra.data146 LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid) R2999.groups
      R2999.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2999.weights by decide +kernel]
        exact R2999.endpoints_ok) (sorted_of_strict _ R2999.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
