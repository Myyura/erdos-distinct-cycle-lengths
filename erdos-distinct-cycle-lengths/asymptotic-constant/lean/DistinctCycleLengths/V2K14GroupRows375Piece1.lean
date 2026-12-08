module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3004
public import DistinctCycleLengths.V2K14LargeTape317
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport3004
public import DistinctCycleLengths.V2K14GroupEvidence3005
public import DistinctCycleLengths.V2K14LargeTape198
public import DistinctCycleLengths.V2K14GroupEvidence3006
public import DistinctCycleLengths.V2K14MidShape021
public import DistinctCycleLengths.V2K14GroupEvidence3007
public import DistinctCycleLengths.V2K14LargeTape146

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3004 : RowHistogram (V2K14MovingAffine23.part7[4]) := by
  let r := V2K14MovingAffine23.part7[4]
  let s := (LargeSpectra.data317.fromTape LargeSpectra.valid317 LargeSpectra.unique317 LargeSpectra.Tape317.bits LargeSpectra.Tape317.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data317.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3004.groups R3004.strict
  · rw [show r.sourceIndex = 3048 by decide +kernel]
    exact R3004.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R3004.tape R3004.word (masks_on_tape LargeSpectra.data317 LargeSpectra.valid317 LargeSpectra.unique317 LargeSpectra.Tape317.bits LargeSpectra.Tape317.valid) R3004.groups
      R3004.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3004.weights by decide +kernel]
        exact R3004.endpoints_ok) (sorted_of_strict _ R3004.strict)

theorem row3005 : RowHistogram (V2K14MovingAffine23.part7[5]) := by
  let r := V2K14MovingAffine23.part7[5]
  let s := (LargeSpectra.data198.fromTape LargeSpectra.valid198 LargeSpectra.unique198 LargeSpectra.Tape198.bits LargeSpectra.Tape198.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data198.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3005.groups R3005.strict
  · rw [show r.sourceIndex = 3049 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3005.tape R3005.word (masks_on_tape LargeSpectra.data198 LargeSpectra.valid198 LargeSpectra.unique198 LargeSpectra.Tape198.bits LargeSpectra.Tape198.valid) R3005.groups
      R3005.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3005.weights by decide +kernel]
        exact R3005.endpoints_ok) (sorted_of_strict _ R3005.strict)

theorem row3006 : RowHistogram (V2K14MovingAffine23.part7[6]) := by
  let r := V2K14MovingAffine23.part7[6]
  let s := MidSpectra.shape21
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3006.groups R3006.strict
  · rw [show r.sourceIndex = 3050 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R3006.tape R3006.word (explicit_masks _) R3006.groups
      R3006.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3006.weights by decide +kernel]
        exact R3006.endpoints_ok) (sorted_of_strict _ R3006.strict)

theorem row3007 : RowHistogram (V2K14MovingAffine23.part7[7]) := by
  let r := V2K14MovingAffine23.part7[7]
  let s := (LargeSpectra.data146.fromTape LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data146.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3007.groups R3007.strict
  · rw [show r.sourceIndex = 3051 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3007.tape R3007.word (masks_on_tape LargeSpectra.data146 LargeSpectra.valid146 LargeSpectra.unique146 LargeSpectra.Tape146.bits LargeSpectra.Tape146.valid) R3007.groups
      R3007.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3007.weights by decide +kernel]
        exact R3007.endpoints_ok) (sorted_of_strict _ R3007.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
