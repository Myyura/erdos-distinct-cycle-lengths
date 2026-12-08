module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2860
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence2861
public import DistinctCycleLengths.V2K14LargeTape081
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2862
public import DistinctCycleLengths.V2K14LargeTape348
public import DistinctCycleLengths.V2K14GroupReport2862
public import DistinctCycleLengths.V2K14GroupEvidence2863
public import DistinctCycleLengths.V2K14LargeTape338
public import DistinctCycleLengths.V2K14GroupReport2863

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2860 : RowHistogram (V2K14MovingAffine22.part5[4]) := by
  let r := V2K14MovingAffine22.part5[4]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2860.groups R2860.strict
  · rw [show r.sourceIndex = 2904 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2860.tape R2860.word (explicit_masks _) R2860.groups
      R2860.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2860.weights by decide +kernel]
        exact R2860.endpoints_ok) (sorted_of_strict _ R2860.strict)

theorem row2861 : RowHistogram (V2K14MovingAffine22.part5[5]) := by
  let r := V2K14MovingAffine22.part5[5]
  let s := (LargeSpectra.data81.fromTape LargeSpectra.valid81 LargeSpectra.unique81 LargeSpectra.Tape081.bits LargeSpectra.Tape081.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data81.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2861.groups R2861.strict
  · rw [show r.sourceIndex = 2905 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2861.tape R2861.word (masks_on_tape LargeSpectra.data81 LargeSpectra.valid81 LargeSpectra.unique81 LargeSpectra.Tape081.bits LargeSpectra.Tape081.valid) R2861.groups
      R2861.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2861.weights by decide +kernel]
        exact R2861.endpoints_ok) (sorted_of_strict _ R2861.strict)

theorem row2862 : RowHistogram (V2K14MovingAffine22.part5[6]) := by
  let r := V2K14MovingAffine22.part5[6]
  let s := (LargeSpectra.data348.fromTape LargeSpectra.valid348 LargeSpectra.unique348 LargeSpectra.Tape348.bits LargeSpectra.Tape348.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data348.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2862.groups R2862.strict
  · rw [show r.sourceIndex = 2906 by decide +kernel]
    exact R2862.catalogue_report
  · exact physical_grouped r s.data.masks 4096 R2862.tape R2862.word (masks_on_tape LargeSpectra.data348 LargeSpectra.valid348 LargeSpectra.unique348 LargeSpectra.Tape348.bits LargeSpectra.Tape348.valid) R2862.groups
      R2862.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2862.weights by decide +kernel]
        exact R2862.endpoints_ok) (sorted_of_strict _ R2862.strict)

theorem row2863 : RowHistogram (V2K14MovingAffine22.part5[7]) := by
  let r := V2K14MovingAffine22.part5[7]
  let s := (LargeSpectra.data338.fromTape LargeSpectra.valid338 LargeSpectra.unique338 LargeSpectra.Tape338.bits LargeSpectra.Tape338.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data338.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2863.groups R2863.strict
  · rw [show r.sourceIndex = 2907 by decide +kernel]
    exact R2863.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2863.tape R2863.word (masks_on_tape LargeSpectra.data338 LargeSpectra.valid338 LargeSpectra.unique338 LargeSpectra.Tape338.bits LargeSpectra.Tape338.valid) R2863.groups
      R2863.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2863.weights by decide +kernel]
        exact R2863.endpoints_ok) (sorted_of_strict _ R2863.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
