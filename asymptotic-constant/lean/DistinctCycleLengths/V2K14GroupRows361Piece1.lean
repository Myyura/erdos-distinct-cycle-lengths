module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2892
public import DistinctCycleLengths.V2K14LargeTape050
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2893
public import DistinctCycleLengths.V2K14LargeTape127
public import DistinctCycleLengths.V2K14GroupEvidence2894
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence2895
public import DistinctCycleLengths.V2K14MidShape052

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2892 : RowHistogram (V2K14MovingAffine22.part9[4]) := by
  let r := V2K14MovingAffine22.part9[4]
  let s := (LargeSpectra.data50.fromTape LargeSpectra.valid50 LargeSpectra.unique50 LargeSpectra.Tape050.bits LargeSpectra.Tape050.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data50.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2892.groups R2892.strict
  · rw [show r.sourceIndex = 2936 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2892.tape R2892.word (masks_on_tape LargeSpectra.data50 LargeSpectra.valid50 LargeSpectra.unique50 LargeSpectra.Tape050.bits LargeSpectra.Tape050.valid) R2892.groups
      R2892.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2892.weights by decide +kernel]
        exact R2892.endpoints_ok) (sorted_of_strict _ R2892.strict)

theorem row2893 : RowHistogram (V2K14MovingAffine22.part9[5]) := by
  let r := V2K14MovingAffine22.part9[5]
  let s := (LargeSpectra.data127.fromTape LargeSpectra.valid127 LargeSpectra.unique127 LargeSpectra.Tape127.bits LargeSpectra.Tape127.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data127.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2893.groups R2893.strict
  · rw [show r.sourceIndex = 2937 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2893.tape R2893.word (masks_on_tape LargeSpectra.data127 LargeSpectra.valid127 LargeSpectra.unique127 LargeSpectra.Tape127.bits LargeSpectra.Tape127.valid) R2893.groups
      R2893.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2893.weights by decide +kernel]
        exact R2893.endpoints_ok) (sorted_of_strict _ R2893.strict)

theorem row2894 : RowHistogram (V2K14MovingAffine22.part9[6]) := by
  let r := V2K14MovingAffine22.part9[6]
  let s := (LargeSpectra.data79.fromTape LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data79.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2894.groups R2894.strict
  · rw [show r.sourceIndex = 2938 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2894.tape R2894.word (masks_on_tape LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2894.groups
      R2894.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2894.weights by decide +kernel]
        exact R2894.endpoints_ok) (sorted_of_strict _ R2894.strict)

theorem row2895 : RowHistogram (V2K14MovingAffine22.part9[7]) := by
  let r := V2K14MovingAffine22.part9[7]
  let s := MidSpectra.shape52
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2895.groups R2895.strict
  · rw [show r.sourceIndex = 2939 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2895.tape R2895.word (explicit_masks _) R2895.groups
      R2895.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2895.weights by decide +kernel]
        exact R2895.endpoints_ok) (sorted_of_strict _ R2895.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
