module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2824
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence2825
public import DistinctCycleLengths.V2K14LargeTape099
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2826
public import DistinctCycleLengths.V2K14GroupEvidence2827
public import DistinctCycleLengths.V2K14LargeTape284
public import DistinctCycleLengths.V2K14GroupReport2827

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2824 : RowHistogram (V2K14MovingAffine22.part1[0]) := by
  let r := V2K14MovingAffine22.part1[0]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2824.groups R2824.strict
  · rw [show r.sourceIndex = 2868 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2824.tape R2824.word (explicit_masks _) R2824.groups
      R2824.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2824.weights by decide +kernel]
        exact R2824.endpoints_ok) (sorted_of_strict _ R2824.strict)

theorem row2825 : RowHistogram (V2K14MovingAffine22.part1[1]) := by
  let r := V2K14MovingAffine22.part1[1]
  let s := (LargeSpectra.data99.fromTape LargeSpectra.valid99 LargeSpectra.unique99 LargeSpectra.Tape099.bits LargeSpectra.Tape099.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data99.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2825.groups R2825.strict
  · rw [show r.sourceIndex = 2869 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2825.tape R2825.word (masks_on_tape LargeSpectra.data99 LargeSpectra.valid99 LargeSpectra.unique99 LargeSpectra.Tape099.bits LargeSpectra.Tape099.valid) R2825.groups
      R2825.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2825.weights by decide +kernel]
        exact R2825.endpoints_ok) (sorted_of_strict _ R2825.strict)

theorem row2826 : RowHistogram (V2K14MovingAffine22.part1[2]) := by
  let r := V2K14MovingAffine22.part1[2]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2826.groups R2826.strict
  · rw [show r.sourceIndex = 2870 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2826.tape R2826.word (explicit_masks _) R2826.groups
      R2826.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2826.weights by decide +kernel]
        exact R2826.endpoints_ok) (sorted_of_strict _ R2826.strict)

theorem row2827 : RowHistogram (V2K14MovingAffine22.part1[3]) := by
  let r := V2K14MovingAffine22.part1[3]
  let s := (LargeSpectra.data284.fromTape LargeSpectra.valid284 LargeSpectra.unique284 LargeSpectra.Tape284.bits LargeSpectra.Tape284.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data284.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2827.groups R2827.strict
  · rw [show r.sourceIndex = 2871 by decide +kernel]
    exact R2827.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2827.tape R2827.word (masks_on_tape LargeSpectra.data284 LargeSpectra.valid284 LargeSpectra.unique284 LargeSpectra.Tape284.bits LargeSpectra.Tape284.valid) R2827.groups
      R2827.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2827.weights by decide +kernel]
        exact R2827.endpoints_ok) (sorted_of_strict _ R2827.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
