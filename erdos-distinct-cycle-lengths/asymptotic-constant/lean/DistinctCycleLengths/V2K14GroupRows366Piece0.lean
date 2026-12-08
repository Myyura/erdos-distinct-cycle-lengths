module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2928
public import DistinctCycleLengths.V2K14LargeTape064
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2929
public import DistinctCycleLengths.V2K14MidShape097
public import DistinctCycleLengths.V2K14GroupEvidence2930
public import DistinctCycleLengths.V2K14MidShape110
public import DistinctCycleLengths.V2K14GroupEvidence2931
public import DistinctCycleLengths.V2K14LargeTape069

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2928 : RowHistogram (V2K14MovingAffine22.part14[0]) := by
  let r := V2K14MovingAffine22.part14[0]
  let s := (LargeSpectra.data64.fromTape LargeSpectra.valid64 LargeSpectra.unique64 LargeSpectra.Tape064.bits LargeSpectra.Tape064.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data64.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2928.groups R2928.strict
  · rw [show r.sourceIndex = 2972 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2928.tape R2928.word (masks_on_tape LargeSpectra.data64 LargeSpectra.valid64 LargeSpectra.unique64 LargeSpectra.Tape064.bits LargeSpectra.Tape064.valid) R2928.groups
      R2928.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2928.weights by decide +kernel]
        exact R2928.endpoints_ok) (sorted_of_strict _ R2928.strict)

theorem row2929 : RowHistogram (V2K14MovingAffine22.part14[1]) := by
  let r := V2K14MovingAffine22.part14[1]
  let s := MidSpectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2929.groups R2929.strict
  · rw [show r.sourceIndex = 2973 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2929.tape R2929.word (explicit_masks _) R2929.groups
      R2929.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2929.weights by decide +kernel]
        exact R2929.endpoints_ok) (sorted_of_strict _ R2929.strict)

theorem row2930 : RowHistogram (V2K14MovingAffine22.part14[2]) := by
  let r := V2K14MovingAffine22.part14[2]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2930.groups R2930.strict
  · rw [show r.sourceIndex = 2974 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R2930.tape R2930.word (explicit_masks _) R2930.groups
      R2930.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2930.weights by decide +kernel]
        exact R2930.endpoints_ok) (sorted_of_strict _ R2930.strict)

theorem row2931 : RowHistogram (V2K14MovingAffine22.part14[3]) := by
  let r := V2K14MovingAffine22.part14[3]
  let s := (LargeSpectra.data69.fromTape LargeSpectra.valid69 LargeSpectra.unique69 LargeSpectra.Tape069.bits LargeSpectra.Tape069.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data69.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2931.groups R2931.strict
  · rw [show r.sourceIndex = 2975 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2931.tape R2931.word (masks_on_tape LargeSpectra.data69 LargeSpectra.valid69 LargeSpectra.unique69 LargeSpectra.Tape069.bits LargeSpectra.Tape069.valid) R2931.groups
      R2931.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2931.weights by decide +kernel]
        exact R2931.endpoints_ok) (sorted_of_strict _ R2931.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
