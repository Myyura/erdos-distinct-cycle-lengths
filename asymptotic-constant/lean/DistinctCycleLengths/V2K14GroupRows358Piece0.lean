module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2864
public import DistinctCycleLengths.V2K14LargeTape254
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2864
public import DistinctCycleLengths.V2K14GroupEvidence2865
public import DistinctCycleLengths.V2K14LargeTape290
public import DistinctCycleLengths.V2K14GroupReport2865
public import DistinctCycleLengths.V2K14GroupEvidence2866
public import DistinctCycleLengths.V2K14MidShape057
public import DistinctCycleLengths.V2K14GroupEvidence2867
public import DistinctCycleLengths.V2K14LargeTape331
public import DistinctCycleLengths.V2K14GroupReport2867

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2864 : RowHistogram (V2K14MovingAffine22.part6[0]) := by
  let r := V2K14MovingAffine22.part6[0]
  let s := (LargeSpectra.data254.fromTape LargeSpectra.valid254 LargeSpectra.unique254 LargeSpectra.Tape254.bits LargeSpectra.Tape254.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data254.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2864.groups R2864.strict
  · rw [show r.sourceIndex = 2908 by decide +kernel]
    exact R2864.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2864.tape R2864.word (masks_on_tape LargeSpectra.data254 LargeSpectra.valid254 LargeSpectra.unique254 LargeSpectra.Tape254.bits LargeSpectra.Tape254.valid) R2864.groups
      R2864.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2864.weights by decide +kernel]
        exact R2864.endpoints_ok) (sorted_of_strict _ R2864.strict)

theorem row2865 : RowHistogram (V2K14MovingAffine22.part6[1]) := by
  let r := V2K14MovingAffine22.part6[1]
  let s := (LargeSpectra.data290.fromTape LargeSpectra.valid290 LargeSpectra.unique290 LargeSpectra.Tape290.bits LargeSpectra.Tape290.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data290.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2865.groups R2865.strict
  · rw [show r.sourceIndex = 2909 by decide +kernel]
    exact R2865.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2865.tape R2865.word (masks_on_tape LargeSpectra.data290 LargeSpectra.valid290 LargeSpectra.unique290 LargeSpectra.Tape290.bits LargeSpectra.Tape290.valid) R2865.groups
      R2865.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2865.weights by decide +kernel]
        exact R2865.endpoints_ok) (sorted_of_strict _ R2865.strict)

theorem row2866 : RowHistogram (V2K14MovingAffine22.part6[2]) := by
  let r := V2K14MovingAffine22.part6[2]
  let s := MidSpectra.shape57
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2866.groups R2866.strict
  · rw [show r.sourceIndex = 2910 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2866.tape R2866.word (explicit_masks _) R2866.groups
      R2866.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2866.weights by decide +kernel]
        exact R2866.endpoints_ok) (sorted_of_strict _ R2866.strict)

theorem row2867 : RowHistogram (V2K14MovingAffine22.part6[3]) := by
  let r := V2K14MovingAffine22.part6[3]
  let s := (LargeSpectra.data331.fromTape LargeSpectra.valid331 LargeSpectra.unique331 LargeSpectra.Tape331.bits LargeSpectra.Tape331.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data331.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2867.groups R2867.strict
  · rw [show r.sourceIndex = 2911 by decide +kernel]
    exact R2867.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2867.tape R2867.word (masks_on_tape LargeSpectra.data331 LargeSpectra.valid331 LargeSpectra.unique331 LargeSpectra.Tape331.bits LargeSpectra.Tape331.valid) R2867.groups
      R2867.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2867.weights by decide +kernel]
        exact R2867.endpoints_ok) (sorted_of_strict _ R2867.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
