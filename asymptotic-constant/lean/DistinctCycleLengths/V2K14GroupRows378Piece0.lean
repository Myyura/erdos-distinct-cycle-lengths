module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3024
public import DistinctCycleLengths.V2K14LargeTape151
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence3025
public import DistinctCycleLengths.V2K14MidShape061
public import DistinctCycleLengths.V2K14GroupEvidence3026
public import DistinctCycleLengths.V2K14LargeTape157
public import DistinctCycleLengths.V2K14GroupEvidence3027
public import DistinctCycleLengths.V2K14MidShape010

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3024 : RowHistogram (V2K14MovingAffine23.part10[0]) := by
  let r := V2K14MovingAffine23.part10[0]
  let s := (LargeSpectra.data151.fromTape LargeSpectra.valid151 LargeSpectra.unique151 LargeSpectra.Tape151.bits LargeSpectra.Tape151.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data151.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3024.groups R3024.strict
  · rw [show r.sourceIndex = 3068 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3024.tape R3024.word (masks_on_tape LargeSpectra.data151 LargeSpectra.valid151 LargeSpectra.unique151 LargeSpectra.Tape151.bits LargeSpectra.Tape151.valid) R3024.groups
      R3024.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3024.weights by decide +kernel]
        exact R3024.endpoints_ok) (sorted_of_strict _ R3024.strict)

theorem row3025 : RowHistogram (V2K14MovingAffine23.part10[1]) := by
  let r := V2K14MovingAffine23.part10[1]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3025.groups R3025.strict
  · rw [show r.sourceIndex = 3069 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R3025.tape R3025.word (explicit_masks _) R3025.groups
      R3025.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3025.weights by decide +kernel]
        exact R3025.endpoints_ok) (sorted_of_strict _ R3025.strict)

theorem row3026 : RowHistogram (V2K14MovingAffine23.part10[2]) := by
  let r := V2K14MovingAffine23.part10[2]
  let s := (LargeSpectra.data157.fromTape LargeSpectra.valid157 LargeSpectra.unique157 LargeSpectra.Tape157.bits LargeSpectra.Tape157.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data157.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3026.groups R3026.strict
  · rw [show r.sourceIndex = 3070 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3026.tape R3026.word (masks_on_tape LargeSpectra.data157 LargeSpectra.valid157 LargeSpectra.unique157 LargeSpectra.Tape157.bits LargeSpectra.Tape157.valid) R3026.groups
      R3026.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3026.weights by decide +kernel]
        exact R3026.endpoints_ok) (sorted_of_strict _ R3026.strict)

theorem row3027 : RowHistogram (V2K14MovingAffine23.part10[3]) := by
  let r := V2K14MovingAffine23.part10[3]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3027.groups R3027.strict
  · rw [show r.sourceIndex = 3071 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R3027.tape R3027.word (explicit_masks _) R3027.groups
      R3027.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3027.weights by decide +kernel]
        exact R3027.endpoints_ok) (sorted_of_strict _ R3027.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
