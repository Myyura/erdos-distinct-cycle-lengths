module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2976
public import DistinctCycleLengths.V2K14LargeTape022
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2977
public import DistinctCycleLengths.V2K14MidShape094
public import DistinctCycleLengths.V2K14GroupEvidence2978
public import DistinctCycleLengths.V2K14MidShape092
public import DistinctCycleLengths.V2K14GroupEvidence2979
public import DistinctCycleLengths.V2K14LargeTape160

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2976 : RowHistogram (V2K14MovingAffine23.part4[0]) := by
  let r := V2K14MovingAffine23.part4[0]
  let s := (LargeSpectra.data22.fromTape LargeSpectra.valid22 LargeSpectra.unique22 LargeSpectra.Tape022.bits LargeSpectra.Tape022.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data22.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2976.groups R2976.strict
  · rw [show r.sourceIndex = 3020 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2976.tape R2976.word (masks_on_tape LargeSpectra.data22 LargeSpectra.valid22 LargeSpectra.unique22 LargeSpectra.Tape022.bits LargeSpectra.Tape022.valid) R2976.groups
      R2976.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2976.weights by decide +kernel]
        exact R2976.endpoints_ok) (sorted_of_strict _ R2976.strict)

theorem row2977 : RowHistogram (V2K14MovingAffine23.part4[1]) := by
  let r := V2K14MovingAffine23.part4[1]
  let s := MidSpectra.shape94
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2977.groups R2977.strict
  · rw [show r.sourceIndex = 3021 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R2977.tape R2977.word (explicit_masks _) R2977.groups
      R2977.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2977.weights by decide +kernel]
        exact R2977.endpoints_ok) (sorted_of_strict _ R2977.strict)

theorem row2978 : RowHistogram (V2K14MovingAffine23.part4[2]) := by
  let r := V2K14MovingAffine23.part4[2]
  let s := MidSpectra.shape92
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2978.groups R2978.strict
  · rw [show r.sourceIndex = 3022 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 172 R2978.tape R2978.word (explicit_masks _) R2978.groups
      R2978.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2978.weights by decide +kernel]
        exact R2978.endpoints_ok) (sorted_of_strict _ R2978.strict)

theorem row2979 : RowHistogram (V2K14MovingAffine23.part4[3]) := by
  let r := V2K14MovingAffine23.part4[3]
  let s := (LargeSpectra.data160.fromTape LargeSpectra.valid160 LargeSpectra.unique160 LargeSpectra.Tape160.bits LargeSpectra.Tape160.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data160.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2979.groups R2979.strict
  · rw [show r.sourceIndex = 3023 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2979.tape R2979.word (masks_on_tape LargeSpectra.data160 LargeSpectra.valid160 LargeSpectra.unique160 LargeSpectra.Tape160.bits LargeSpectra.Tape160.valid) R2979.groups
      R2979.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2979.weights by decide +kernel]
        exact R2979.endpoints_ok) (sorted_of_strict _ R2979.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
