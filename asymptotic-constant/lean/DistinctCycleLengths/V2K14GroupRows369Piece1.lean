module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2956
public import DistinctCycleLengths.V2K14LargeTape032
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2957
public import DistinctCycleLengths.V2K14MidShape105
public import DistinctCycleLengths.V2K14GroupEvidence2958
public import DistinctCycleLengths.V2K14LargeTape003
public import DistinctCycleLengths.V2K14GroupEvidence2959
public import DistinctCycleLengths.V2K14LargeTape146

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2956 : RowHistogram (V2K14MovingAffine23.part1[4]) := by
  let r := V2K14MovingAffine23.part1[4]
  let s := (LargeSpectra.data32.fromTape LargeSpectra.valid32 LargeSpectra.unique32 LargeSpectra.Tape032.bits LargeSpectra.Tape032.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data32.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2956.groups R2956.strict
  · rw [show r.sourceIndex = 3000 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2956.tape R2956.word (masks_on_tape LargeSpectra.data32 LargeSpectra.valid32 LargeSpectra.unique32 LargeSpectra.Tape032.bits LargeSpectra.Tape032.valid) R2956.groups
      R2956.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2956.weights by decide +kernel]
        exact R2956.endpoints_ok) (sorted_of_strict _ R2956.strict)

theorem row2957 : RowHistogram (V2K14MovingAffine23.part1[5]) := by
  let r := V2K14MovingAffine23.part1[5]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2957.groups R2957.strict
  · rw [show r.sourceIndex = 3001 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2957.tape R2957.word (explicit_masks _) R2957.groups
      R2957.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2957.weights by decide +kernel]
        exact R2957.endpoints_ok) (sorted_of_strict _ R2957.strict)

theorem row2958 : RowHistogram (V2K14MovingAffine23.part1[6]) := by
  let r := V2K14MovingAffine23.part1[6]
  let s := (LargeSpectra.data3.fromTape LargeSpectra.valid3 LargeSpectra.unique3 LargeSpectra.Tape003.bits LargeSpectra.Tape003.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data3.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2958.groups R2958.strict
  · rw [show r.sourceIndex = 3002 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2958.tape R2958.word (masks_on_tape LargeSpectra.data3 LargeSpectra.valid3 LargeSpectra.unique3 LargeSpectra.Tape003.bits LargeSpectra.Tape003.valid) R2958.groups
      R2958.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2958.weights by decide +kernel]
        exact R2958.endpoints_ok) (sorted_of_strict _ R2958.strict)

theorem row2959 : RowHistogram (V2K14MovingAffine23.part1[7]) := by
  let r := V2K14MovingAffine23.part1[7]
  let s := (LargeSpectra.data146.fromTape LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data146.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2959.groups R2959.strict
  · rw [show r.sourceIndex = 3003 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2959.tape R2959.word (masks_on_tape LargeSpectra.data146 LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid) R2959.groups
      R2959.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2959.weights by decide +kernel]
        exact R2959.endpoints_ok) (sorted_of_strict _ R2959.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
