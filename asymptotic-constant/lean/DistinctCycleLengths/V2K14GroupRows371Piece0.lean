module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2968
public import DistinctCycleLengths.V2K14LargeTape034
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2969
public import DistinctCycleLengths.V2K14MidShape041
public import DistinctCycleLengths.V2K14GroupEvidence2970
public import DistinctCycleLengths.V2K14LargeTape202
public import DistinctCycleLengths.V2K14GroupEvidence2971
public import DistinctCycleLengths.V2K14MidShape032

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2968 : RowHistogram (V2K14MovingAffine23.part3[0]) := by
  let r := V2K14MovingAffine23.part3[0]
  let s := (LargeSpectra.data34.fromTape LargeSpectra.valid34 LargeSpectra.unique34 LargeSpectra.Tape034.bits LargeSpectra.Tape034.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data34.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2968.groups R2968.strict
  · rw [show r.sourceIndex = 3012 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2968.tape R2968.word (masks_on_tape LargeSpectra.data34 LargeSpectra.valid34 LargeSpectra.unique34 LargeSpectra.Tape034.bits LargeSpectra.Tape034.valid) R2968.groups
      R2968.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2968.weights by decide +kernel]
        exact R2968.endpoints_ok) (sorted_of_strict _ R2968.strict)

theorem row2969 : RowHistogram (V2K14MovingAffine23.part3[1]) := by
  let r := V2K14MovingAffine23.part3[1]
  let s := MidSpectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2969.groups R2969.strict
  · rw [show r.sourceIndex = 3013 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2969.tape R2969.word (explicit_masks _) R2969.groups
      R2969.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2969.weights by decide +kernel]
        exact R2969.endpoints_ok) (sorted_of_strict _ R2969.strict)

theorem row2970 : RowHistogram (V2K14MovingAffine23.part3[2]) := by
  let r := V2K14MovingAffine23.part3[2]
  let s := (LargeSpectra.data202.fromTape LargeSpectra.valid202 LargeSpectra.unique202 LargeSpectra.Tape202.bits LargeSpectra.Tape202.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data202.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2970.groups R2970.strict
  · rw [show r.sourceIndex = 3014 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2970.tape R2970.word (masks_on_tape LargeSpectra.data202 LargeSpectra.valid202 LargeSpectra.unique202 LargeSpectra.Tape202.bits LargeSpectra.Tape202.valid) R2970.groups
      R2970.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2970.weights by decide +kernel]
        exact R2970.endpoints_ok) (sorted_of_strict _ R2970.strict)

theorem row2971 : RowHistogram (V2K14MovingAffine23.part3[3]) := by
  let r := V2K14MovingAffine23.part3[3]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2971.groups R2971.strict
  · rw [show r.sourceIndex = 3015 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R2971.tape R2971.word (explicit_masks _) R2971.groups
      R2971.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2971.weights by decide +kernel]
        exact R2971.endpoints_ok) (sorted_of_strict _ R2971.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
