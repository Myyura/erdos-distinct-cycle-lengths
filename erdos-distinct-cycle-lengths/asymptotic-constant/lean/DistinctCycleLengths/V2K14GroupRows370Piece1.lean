module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2964
public import DistinctCycleLengths.V2K14LargeTape028
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2965
public import DistinctCycleLengths.V2K14LargeTape015
public import DistinctCycleLengths.V2K14GroupEvidence2966
public import DistinctCycleLengths.V2K14LargeTape280
public import DistinctCycleLengths.V2K14GroupReport2966
public import DistinctCycleLengths.V2K14GroupEvidence2967
public import DistinctCycleLengths.V2K14MidShape021

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2964 : RowHistogram (V2K14MovingAffine23.part2[4]) := by
  let r := V2K14MovingAffine23.part2[4]
  let s := (LargeSpectra.data28.fromTape LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data28.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2964.groups R2964.strict
  · rw [show r.sourceIndex = 3008 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2964.tape R2964.word (masks_on_tape LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R2964.groups
      R2964.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2964.weights by decide +kernel]
        exact R2964.endpoints_ok) (sorted_of_strict _ R2964.strict)

theorem row2965 : RowHistogram (V2K14MovingAffine23.part2[5]) := by
  let r := V2K14MovingAffine23.part2[5]
  let s := (LargeSpectra.data15.fromTape LargeSpectra.valid15 LargeSpectra.unique15 LargeSpectra.Tape015.bits LargeSpectra.Tape015.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data15.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2965.groups R2965.strict
  · rw [show r.sourceIndex = 3009 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2965.tape R2965.word (masks_on_tape LargeSpectra.data15 LargeSpectra.valid15 LargeSpectra.unique15 LargeSpectra.Tape015.bits LargeSpectra.Tape015.valid) R2965.groups
      R2965.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2965.weights by decide +kernel]
        exact R2965.endpoints_ok) (sorted_of_strict _ R2965.strict)

theorem row2966 : RowHistogram (V2K14MovingAffine23.part2[6]) := by
  let r := V2K14MovingAffine23.part2[6]
  let s := (LargeSpectra.data280.fromTape LargeSpectra.valid280 LargeSpectra.unique280 LargeSpectra.Tape280.bits LargeSpectra.Tape280.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data280.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2966.groups R2966.strict
  · rw [show r.sourceIndex = 3010 by decide +kernel]
    exact R2966.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2966.tape R2966.word (masks_on_tape LargeSpectra.data280 LargeSpectra.valid280 LargeSpectra.unique280 LargeSpectra.Tape280.bits LargeSpectra.Tape280.valid) R2966.groups
      R2966.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2966.weights by decide +kernel]
        exact R2966.endpoints_ok) (sorted_of_strict _ R2966.strict)

theorem row2967 : RowHistogram (V2K14MovingAffine23.part2[7]) := by
  let r := V2K14MovingAffine23.part2[7]
  let s := MidSpectra.shape21
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2967.groups R2967.strict
  · rw [show r.sourceIndex = 3011 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2967.tape R2967.word (explicit_masks _) R2967.groups
      R2967.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2967.weights by decide +kernel]
        exact R2967.endpoints_ok) (sorted_of_strict _ R2967.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
