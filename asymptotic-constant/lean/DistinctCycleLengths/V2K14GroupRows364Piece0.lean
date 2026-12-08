module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2912
public import DistinctCycleLengths.V2K14MidShape109
public import DistinctCycleLengths.V2K14GroupEvidence2913
public import DistinctCycleLengths.V2K14LargeTape061
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2914
public import DistinctCycleLengths.V2K14LargeTape113
public import DistinctCycleLengths.V2K14GroupEvidence2915
public import DistinctCycleLengths.V2K14LargeTape179

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2912 : RowHistogram (V2K14MovingAffine22.part12[0]) := by
  let r := V2K14MovingAffine22.part12[0]
  let s := MidSpectra.shape109
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2912.groups R2912.strict
  · rw [show r.sourceIndex = 2956 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 174 R2912.tape R2912.word (explicit_masks _) R2912.groups
      R2912.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2912.weights by decide +kernel]
        exact R2912.endpoints_ok) (sorted_of_strict _ R2912.strict)

theorem row2913 : RowHistogram (V2K14MovingAffine22.part12[1]) := by
  let r := V2K14MovingAffine22.part12[1]
  let s := (LargeSpectra.data61.fromTape LargeSpectra.valid61 LargeSpectra.unique61 LargeSpectra.Tape061.bits LargeSpectra.Tape061.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data61.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2913.groups R2913.strict
  · rw [show r.sourceIndex = 2957 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2913.tape R2913.word (masks_on_tape LargeSpectra.data61 LargeSpectra.valid61 LargeSpectra.unique61 LargeSpectra.Tape061.bits LargeSpectra.Tape061.valid) R2913.groups
      R2913.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2913.weights by decide +kernel]
        exact R2913.endpoints_ok) (sorted_of_strict _ R2913.strict)

theorem row2914 : RowHistogram (V2K14MovingAffine22.part12[2]) := by
  let r := V2K14MovingAffine22.part12[2]
  let s := (LargeSpectra.data113.fromTape LargeSpectra.valid113 LargeSpectra.unique113 LargeSpectra.Tape113.bits LargeSpectra.Tape113.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data113.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2914.groups R2914.strict
  · rw [show r.sourceIndex = 2958 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2914.tape R2914.word (masks_on_tape LargeSpectra.data113 LargeSpectra.valid113 LargeSpectra.unique113 LargeSpectra.Tape113.bits LargeSpectra.Tape113.valid) R2914.groups
      R2914.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2914.weights by decide +kernel]
        exact R2914.endpoints_ok) (sorted_of_strict _ R2914.strict)

theorem row2915 : RowHistogram (V2K14MovingAffine22.part12[3]) := by
  let r := V2K14MovingAffine22.part12[3]
  let s := (LargeSpectra.data179.fromTape LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data179.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2915.groups R2915.strict
  · rw [show r.sourceIndex = 2959 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2915.tape R2915.word (masks_on_tape LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2915.groups
      R2915.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2915.weights by decide +kernel]
        exact R2915.endpoints_ok) (sorted_of_strict _ R2915.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
