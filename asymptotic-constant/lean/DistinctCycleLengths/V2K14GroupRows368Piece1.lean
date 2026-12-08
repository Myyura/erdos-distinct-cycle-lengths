module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2948
public import DistinctCycleLengths.V2K14LargeTape016
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2949
public import DistinctCycleLengths.V2K14LargeTape293
public import DistinctCycleLengths.V2K14GroupReport2949
public import DistinctCycleLengths.V2K14GroupEvidence2950
public import DistinctCycleLengths.V2K14LargeTape200
public import DistinctCycleLengths.V2K14GroupEvidence2951
public import DistinctCycleLengths.V2K14LargeTape059

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2948 : RowHistogram (V2K14MovingAffine23.part0[4]) := by
  let r := V2K14MovingAffine23.part0[4]
  let s := (LargeSpectra.data16.fromTape LargeSpectra.valid16 LargeSpectra.unique16 LargeSpectra.Tape016.bits LargeSpectra.Tape016.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data16.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2948.groups R2948.strict
  · rw [show r.sourceIndex = 2992 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2948.tape R2948.word (masks_on_tape LargeSpectra.data16 LargeSpectra.valid16 LargeSpectra.unique16 LargeSpectra.Tape016.bits LargeSpectra.Tape016.valid) R2948.groups
      R2948.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2948.weights by decide +kernel]
        exact R2948.endpoints_ok) (sorted_of_strict _ R2948.strict)

theorem row2949 : RowHistogram (V2K14MovingAffine23.part0[5]) := by
  let r := V2K14MovingAffine23.part0[5]
  let s := (LargeSpectra.data293.fromTape LargeSpectra.valid293 LargeSpectra.unique293 LargeSpectra.Tape293.bits LargeSpectra.Tape293.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data293.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2949.groups R2949.strict
  · rw [show r.sourceIndex = 2993 by decide +kernel]
    exact R2949.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2949.tape R2949.word (masks_on_tape LargeSpectra.data293 LargeSpectra.valid293 LargeSpectra.unique293 LargeSpectra.Tape293.bits LargeSpectra.Tape293.valid) R2949.groups
      R2949.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2949.weights by decide +kernel]
        exact R2949.endpoints_ok) (sorted_of_strict _ R2949.strict)

theorem row2950 : RowHistogram (V2K14MovingAffine23.part0[6]) := by
  let r := V2K14MovingAffine23.part0[6]
  let s := (LargeSpectra.data200.fromTape LargeSpectra.valid200 LargeSpectra.unique200 LargeSpectra.Tape200.bits LargeSpectra.Tape200.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data200.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2950.groups R2950.strict
  · rw [show r.sourceIndex = 2994 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2950.tape R2950.word (masks_on_tape LargeSpectra.data200 LargeSpectra.valid200 LargeSpectra.unique200 LargeSpectra.Tape200.bits LargeSpectra.Tape200.valid) R2950.groups
      R2950.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2950.weights by decide +kernel]
        exact R2950.endpoints_ok) (sorted_of_strict _ R2950.strict)

theorem row2951 : RowHistogram (V2K14MovingAffine23.part0[7]) := by
  let r := V2K14MovingAffine23.part0[7]
  let s := (LargeSpectra.data59.fromTape LargeSpectra.valid59 LargeSpectra.unique59 LargeSpectra.Tape059.bits LargeSpectra.Tape059.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data59.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2951.groups R2951.strict
  · rw [show r.sourceIndex = 2995 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2951.tape R2951.word (masks_on_tape LargeSpectra.data59 LargeSpectra.valid59 LargeSpectra.unique59 LargeSpectra.Tape059.bits LargeSpectra.Tape059.valid) R2951.groups
      R2951.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2951.weights by decide +kernel]
        exact R2951.endpoints_ok) (sorted_of_strict _ R2951.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
