module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2836
public import DistinctCycleLengths.V2K14LargeTape281
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2836
public import DistinctCycleLengths.V2K14GroupEvidence2837
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence2838
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence2839
public import DistinctCycleLengths.V2K14LargeTape179

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2836 : RowHistogram (V2K14MovingAffine22.part2[4]) := by
  let r := V2K14MovingAffine22.part2[4]
  let s := (LargeSpectra.data281.fromTape LargeSpectra.valid281 LargeSpectra.unique281 LargeSpectra.Tape281.bits LargeSpectra.Tape281.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data281.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2836.groups R2836.strict
  · rw [show r.sourceIndex = 2880 by decide +kernel]
    exact R2836.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2836.tape R2836.word (masks_on_tape LargeSpectra.data281 LargeSpectra.valid281 LargeSpectra.unique281 LargeSpectra.Tape281.bits LargeSpectra.Tape281.valid) R2836.groups
      R2836.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2836.weights by decide +kernel]
        exact R2836.endpoints_ok) (sorted_of_strict _ R2836.strict)

theorem row2837 : RowHistogram (V2K14MovingAffine22.part2[5]) := by
  let r := V2K14MovingAffine22.part2[5]
  let s := (LargeSpectra.data79.fromTape LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data79.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2837.groups R2837.strict
  · rw [show r.sourceIndex = 2881 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2837.tape R2837.word (masks_on_tape LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2837.groups
      R2837.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2837.weights by decide +kernel]
        exact R2837.endpoints_ok) (sorted_of_strict _ R2837.strict)

theorem row2838 : RowHistogram (V2K14MovingAffine22.part2[6]) := by
  let r := V2K14MovingAffine22.part2[6]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2838.groups R2838.strict
  · rw [show r.sourceIndex = 2882 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2838.tape R2838.word (explicit_masks _) R2838.groups
      R2838.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2838.weights by decide +kernel]
        exact R2838.endpoints_ok) (sorted_of_strict _ R2838.strict)

theorem row2839 : RowHistogram (V2K14MovingAffine22.part2[7]) := by
  let r := V2K14MovingAffine22.part2[7]
  let s := (LargeSpectra.data179.fromTape LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data179.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2839.groups R2839.strict
  · rw [show r.sourceIndex = 2883 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2839.tape R2839.word (masks_on_tape LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2839.groups
      R2839.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2839.weights by decide +kernel]
        exact R2839.endpoints_ok) (sorted_of_strict _ R2839.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
