module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2896
public import DistinctCycleLengths.V2K14LargeTape115
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2897
public import DistinctCycleLengths.V2K14LargeTape060
public import DistinctCycleLengths.V2K14GroupEvidence2898
public import DistinctCycleLengths.V2K14MidShape070
public import DistinctCycleLengths.V2K14GroupEvidence2899
public import DistinctCycleLengths.V2K14LargeTape181

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2896 : RowHistogram (V2K14MovingAffine22.part10[0]) := by
  let r := V2K14MovingAffine22.part10[0]
  let s := (LargeSpectra.data115.fromTape LargeSpectra.valid115 LargeSpectra.unique115 LargeSpectra.Tape115.bits LargeSpectra.Tape115.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data115.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2896.groups R2896.strict
  · rw [show r.sourceIndex = 2940 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2896.tape R2896.word (masks_on_tape LargeSpectra.data115 LargeSpectra.valid115 LargeSpectra.unique115 LargeSpectra.Tape115.bits LargeSpectra.Tape115.valid) R2896.groups
      R2896.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2896.weights by decide +kernel]
        exact R2896.endpoints_ok) (sorted_of_strict _ R2896.strict)

theorem row2897 : RowHistogram (V2K14MovingAffine22.part10[1]) := by
  let r := V2K14MovingAffine22.part10[1]
  let s := (LargeSpectra.data60.fromTape LargeSpectra.valid60 LargeSpectra.unique60 LargeSpectra.Tape060.bits LargeSpectra.Tape060.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data60.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2897.groups R2897.strict
  · rw [show r.sourceIndex = 2941 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2897.tape R2897.word (masks_on_tape LargeSpectra.data60 LargeSpectra.valid60 LargeSpectra.unique60 LargeSpectra.Tape060.bits LargeSpectra.Tape060.valid) R2897.groups
      R2897.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2897.weights by decide +kernel]
        exact R2897.endpoints_ok) (sorted_of_strict _ R2897.strict)

theorem row2898 : RowHistogram (V2K14MovingAffine22.part10[2]) := by
  let r := V2K14MovingAffine22.part10[2]
  let s := MidSpectra.shape70
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2898.groups R2898.strict
  · rw [show r.sourceIndex = 2942 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 197 R2898.tape R2898.word (explicit_masks _) R2898.groups
      R2898.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2898.weights by decide +kernel]
        exact R2898.endpoints_ok) (sorted_of_strict _ R2898.strict)

theorem row2899 : RowHistogram (V2K14MovingAffine22.part10[3]) := by
  let r := V2K14MovingAffine22.part10[3]
  let s := (LargeSpectra.data181.fromTape LargeSpectra.valid181 LargeSpectra.unique181 LargeSpectra.Tape181.bits LargeSpectra.Tape181.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data181.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2899.groups R2899.strict
  · rw [show r.sourceIndex = 2943 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2899.tape R2899.word (masks_on_tape LargeSpectra.data181 LargeSpectra.valid181 LargeSpectra.unique181 LargeSpectra.Tape181.bits LargeSpectra.Tape181.valid) R2899.groups
      R2899.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2899.weights by decide +kernel]
        exact R2899.endpoints_ok) (sorted_of_strict _ R2899.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
