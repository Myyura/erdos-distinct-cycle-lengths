module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2960
public import DistinctCycleLengths.V2K14LargeTape128
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2961
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence2962
public import DistinctCycleLengths.V2K14LargeTape280
public import DistinctCycleLengths.V2K14GroupReport2962
public import DistinctCycleLengths.V2K14GroupEvidence2963
public import DistinctCycleLengths.V2K14LargeTape228
public import DistinctCycleLengths.V2K14GroupReport2963

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2960 : RowHistogram (V2K14MovingAffine23.part2[0]) := by
  let r := V2K14MovingAffine23.part2[0]
  let s := (LargeSpectra.data128.fromTape LargeSpectra.valid128 LargeSpectra.unique128 LargeSpectra.Tape128.bits LargeSpectra.Tape128.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data128.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2960.groups R2960.strict
  · rw [show r.sourceIndex = 3004 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2960.tape R2960.word (masks_on_tape LargeSpectra.data128 LargeSpectra.valid128 LargeSpectra.unique128 LargeSpectra.Tape128.bits LargeSpectra.Tape128.valid) R2960.groups
      R2960.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2960.weights by decide +kernel]
        exact R2960.endpoints_ok) (sorted_of_strict _ R2960.strict)

theorem row2961 : RowHistogram (V2K14MovingAffine23.part2[1]) := by
  let r := V2K14MovingAffine23.part2[1]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2961.groups R2961.strict
  · rw [show r.sourceIndex = 3005 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2961.tape R2961.word (explicit_masks _) R2961.groups
      R2961.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2961.weights by decide +kernel]
        exact R2961.endpoints_ok) (sorted_of_strict _ R2961.strict)

theorem row2962 : RowHistogram (V2K14MovingAffine23.part2[2]) := by
  let r := V2K14MovingAffine23.part2[2]
  let s := (LargeSpectra.data280.fromTape LargeSpectra.valid280 LargeSpectra.unique280 LargeSpectra.Tape280.bits LargeSpectra.Tape280.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data280.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2962.groups R2962.strict
  · rw [show r.sourceIndex = 3006 by decide +kernel]
    exact R2962.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2962.tape R2962.word (masks_on_tape LargeSpectra.data280 LargeSpectra.valid280 LargeSpectra.unique280 LargeSpectra.Tape280.bits LargeSpectra.Tape280.valid) R2962.groups
      R2962.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2962.weights by decide +kernel]
        exact R2962.endpoints_ok) (sorted_of_strict _ R2962.strict)

theorem row2963 : RowHistogram (V2K14MovingAffine23.part2[3]) := by
  let r := V2K14MovingAffine23.part2[3]
  let s := (LargeSpectra.data228.fromTape LargeSpectra.valid228 LargeSpectra.unique228 LargeSpectra.Tape228.bits LargeSpectra.Tape228.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data228.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2963.groups R2963.strict
  · rw [show r.sourceIndex = 3007 by decide +kernel]
    exact R2963.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2963.tape R2963.word (masks_on_tape LargeSpectra.data228 LargeSpectra.valid228 LargeSpectra.unique228 LargeSpectra.Tape228.bits LargeSpectra.Tape228.valid) R2963.groups
      R2963.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2963.weights by decide +kernel]
        exact R2963.endpoints_ok) (sorted_of_strict _ R2963.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
