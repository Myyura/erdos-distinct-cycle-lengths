module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2992
public import DistinctCycleLengths.V2K14LargeTape212
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2993
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence2994
public import DistinctCycleLengths.V2K14GroupEvidence2995
public import DistinctCycleLengths.V2K14LargeTape208

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2992 : RowHistogram (V2K14MovingAffine23.part6[0]) := by
  let r := V2K14MovingAffine23.part6[0]
  let s := (LargeSpectra.data212.fromTape LargeSpectra.valid212 LargeSpectra.unique212 LargeSpectra.Tape212.bits LargeSpectra.Tape212.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data212.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2992.groups R2992.strict
  · rw [show r.sourceIndex = 3036 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2992.tape R2992.word (masks_on_tape LargeSpectra.data212 LargeSpectra.valid212 LargeSpectra.unique212 LargeSpectra.Tape212.bits LargeSpectra.Tape212.valid) R2992.groups
      R2992.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2992.weights by decide +kernel]
        exact R2992.endpoints_ok) (sorted_of_strict _ R2992.strict)

theorem row2993 : RowHistogram (V2K14MovingAffine23.part6[1]) := by
  let r := V2K14MovingAffine23.part6[1]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2993.groups R2993.strict
  · rw [show r.sourceIndex = 3037 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2993.tape R2993.word (explicit_masks _) R2993.groups
      R2993.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2993.weights by decide +kernel]
        exact R2993.endpoints_ok) (sorted_of_strict _ R2993.strict)

theorem row2994 : RowHistogram (V2K14MovingAffine23.part6[2]) := by
  let r := V2K14MovingAffine23.part6[2]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2994.groups R2994.strict
  · rw [show r.sourceIndex = 3038 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2994.tape R2994.word (explicit_masks _) R2994.groups
      R2994.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2994.weights by decide +kernel]
        exact R2994.endpoints_ok) (sorted_of_strict _ R2994.strict)

theorem row2995 : RowHistogram (V2K14MovingAffine23.part6[3]) := by
  let r := V2K14MovingAffine23.part6[3]
  let s := (LargeSpectra.data208.fromTape LargeSpectra.valid208 LargeSpectra.unique208 LargeSpectra.Tape208.bits LargeSpectra.Tape208.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data208.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2995.groups R2995.strict
  · rw [show r.sourceIndex = 3039 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2995.tape R2995.word (masks_on_tape LargeSpectra.data208 LargeSpectra.valid208 LargeSpectra.unique208 LargeSpectra.Tape208.bits LargeSpectra.Tape208.valid) R2995.groups
      R2995.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2995.weights by decide +kernel]
        exact R2995.endpoints_ok) (sorted_of_strict _ R2995.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
