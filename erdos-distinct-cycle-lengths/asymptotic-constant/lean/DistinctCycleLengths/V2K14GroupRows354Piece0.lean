module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2832
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence2833
public import DistinctCycleLengths.V2K14LargeTape232
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2833
public import DistinctCycleLengths.V2K14GroupEvidence2834
public import DistinctCycleLengths.V2K14LargeTape324
public import DistinctCycleLengths.V2K14GroupReport2834
public import DistinctCycleLengths.V2K14GroupEvidence2835
public import DistinctCycleLengths.V2K14MidShape110

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2832 : RowHistogram (V2K14MovingAffine22.part2[0]) := by
  let r := V2K14MovingAffine22.part2[0]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2832.groups R2832.strict
  · rw [show r.sourceIndex = 2876 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2832.tape R2832.word (explicit_masks _) R2832.groups
      R2832.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2832.weights by decide +kernel]
        exact R2832.endpoints_ok) (sorted_of_strict _ R2832.strict)

theorem row2833 : RowHistogram (V2K14MovingAffine22.part2[1]) := by
  let r := V2K14MovingAffine22.part2[1]
  let s := (LargeSpectra.data232.fromTape LargeSpectra.valid232 LargeSpectra.unique232 LargeSpectra.Tape232.bits LargeSpectra.Tape232.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data232.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2833.groups R2833.strict
  · rw [show r.sourceIndex = 2877 by decide +kernel]
    exact R2833.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2833.tape R2833.word (masks_on_tape LargeSpectra.data232 LargeSpectra.valid232 LargeSpectra.unique232 LargeSpectra.Tape232.bits LargeSpectra.Tape232.valid) R2833.groups
      R2833.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2833.weights by decide +kernel]
        exact R2833.endpoints_ok) (sorted_of_strict _ R2833.strict)

theorem row2834 : RowHistogram (V2K14MovingAffine22.part2[2]) := by
  let r := V2K14MovingAffine22.part2[2]
  let s := (LargeSpectra.data324.fromTape LargeSpectra.valid324 LargeSpectra.unique324 LargeSpectra.Tape324.bits LargeSpectra.Tape324.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data324.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2834.groups R2834.strict
  · rw [show r.sourceIndex = 2878 by decide +kernel]
    exact R2834.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2834.tape R2834.word (masks_on_tape LargeSpectra.data324 LargeSpectra.valid324 LargeSpectra.unique324 LargeSpectra.Tape324.bits LargeSpectra.Tape324.valid) R2834.groups
      R2834.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2834.weights by decide +kernel]
        exact R2834.endpoints_ok) (sorted_of_strict _ R2834.strict)

theorem row2835 : RowHistogram (V2K14MovingAffine22.part2[3]) := by
  let r := V2K14MovingAffine22.part2[3]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2835.groups R2835.strict
  · rw [show r.sourceIndex = 2879 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R2835.tape R2835.word (explicit_masks _) R2835.groups
      R2835.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2835.weights by decide +kernel]
        exact R2835.endpoints_ok) (sorted_of_strict _ R2835.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
