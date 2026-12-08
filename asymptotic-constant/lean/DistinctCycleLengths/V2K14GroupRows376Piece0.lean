module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3008
public import DistinctCycleLengths.V2K14LargeTape022
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence3009
public import DistinctCycleLengths.V2K14LargeTape175
public import DistinctCycleLengths.V2K14GroupEvidence3010
public import DistinctCycleLengths.V2K14MidShape010
public import DistinctCycleLengths.V2K14GroupEvidence3011
public import DistinctCycleLengths.V2K14LargeTape044

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3008 : RowHistogram (V2K14MovingAffine23.part8[0]) := by
  let r := V2K14MovingAffine23.part8[0]
  let s := (LargeSpectra.data22.fromTape LargeSpectra.valid22 LargeSpectra.unique22 LargeSpectra.Tape022.bits LargeSpectra.Tape022.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data22.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3008.groups R3008.strict
  · rw [show r.sourceIndex = 3052 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R3008.tape R3008.word (masks_on_tape LargeSpectra.data22 LargeSpectra.valid22 LargeSpectra.unique22 LargeSpectra.Tape022.bits LargeSpectra.Tape022.valid) R3008.groups
      R3008.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3008.weights by decide +kernel]
        exact R3008.endpoints_ok) (sorted_of_strict _ R3008.strict)

theorem row3009 : RowHistogram (V2K14MovingAffine23.part8[1]) := by
  let r := V2K14MovingAffine23.part8[1]
  let s := (LargeSpectra.data175.fromTape LargeSpectra.valid175 LargeSpectra.unique175 LargeSpectra.Tape175.bits LargeSpectra.Tape175.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data175.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3009.groups R3009.strict
  · rw [show r.sourceIndex = 3053 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3009.tape R3009.word (masks_on_tape LargeSpectra.data175 LargeSpectra.valid175 LargeSpectra.unique175 LargeSpectra.Tape175.bits LargeSpectra.Tape175.valid) R3009.groups
      R3009.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3009.weights by decide +kernel]
        exact R3009.endpoints_ok) (sorted_of_strict _ R3009.strict)

theorem row3010 : RowHistogram (V2K14MovingAffine23.part8[2]) := by
  let r := V2K14MovingAffine23.part8[2]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3010.groups R3010.strict
  · rw [show r.sourceIndex = 3054 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R3010.tape R3010.word (explicit_masks _) R3010.groups
      R3010.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3010.weights by decide +kernel]
        exact R3010.endpoints_ok) (sorted_of_strict _ R3010.strict)

theorem row3011 : RowHistogram (V2K14MovingAffine23.part8[3]) := by
  let r := V2K14MovingAffine23.part8[3]
  let s := (LargeSpectra.data44.fromTape LargeSpectra.valid44 LargeSpectra.unique44 LargeSpectra.Tape044.bits LargeSpectra.Tape044.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data44.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3011.groups R3011.strict
  · rw [show r.sourceIndex = 3055 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R3011.tape R3011.word (masks_on_tape LargeSpectra.data44 LargeSpectra.valid44 LargeSpectra.unique44 LargeSpectra.Tape044.bits LargeSpectra.Tape044.valid) R3011.groups
      R3011.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3011.weights by decide +kernel]
        exact R3011.endpoints_ok) (sorted_of_strict _ R3011.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
