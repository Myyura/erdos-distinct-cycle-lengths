module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2916
public import DistinctCycleLengths.V2K14LargeTape029
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2917
public import DistinctCycleLengths.V2K14MidShape129
public import DistinctCycleLengths.V2K14GroupEvidence2918
public import DistinctCycleLengths.V2K14LargeTape290
public import DistinctCycleLengths.V2K14GroupReport2918
public import DistinctCycleLengths.V2K14GroupEvidence2919
public import DistinctCycleLengths.V2K14LargeTape013

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2916 : RowHistogram (V2K14MovingAffine22.part12[4]) := by
  let r := V2K14MovingAffine22.part12[4]
  let s := (LargeSpectra.data29.fromTape LargeSpectra.valid29 LargeSpectra.unique29 LargeSpectra.Tape029.bits LargeSpectra.Tape029.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data29.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2916.groups R2916.strict
  · rw [show r.sourceIndex = 2960 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2916.tape R2916.word (masks_on_tape LargeSpectra.data29 LargeSpectra.valid29 LargeSpectra.unique29 LargeSpectra.Tape029.bits LargeSpectra.Tape029.valid) R2916.groups
      R2916.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2916.weights by decide +kernel]
        exact R2916.endpoints_ok) (sorted_of_strict _ R2916.strict)

theorem row2917 : RowHistogram (V2K14MovingAffine22.part12[5]) := by
  let r := V2K14MovingAffine22.part12[5]
  let s := MidSpectra.shape129
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2917.groups R2917.strict
  · rw [show r.sourceIndex = 2961 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2917.tape R2917.word (explicit_masks _) R2917.groups
      R2917.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2917.weights by decide +kernel]
        exact R2917.endpoints_ok) (sorted_of_strict _ R2917.strict)

theorem row2918 : RowHistogram (V2K14MovingAffine22.part12[6]) := by
  let r := V2K14MovingAffine22.part12[6]
  let s := (LargeSpectra.data290.fromTape LargeSpectra.valid290 LargeSpectra.unique290 LargeSpectra.Tape290.bits LargeSpectra.Tape290.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data290.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2918.groups R2918.strict
  · rw [show r.sourceIndex = 2962 by decide +kernel]
    exact R2918.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2918.tape R2918.word (masks_on_tape LargeSpectra.data290 LargeSpectra.valid290 LargeSpectra.unique290 LargeSpectra.Tape290.bits LargeSpectra.Tape290.valid) R2918.groups
      R2918.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2918.weights by decide +kernel]
        exact R2918.endpoints_ok) (sorted_of_strict _ R2918.strict)

theorem row2919 : RowHistogram (V2K14MovingAffine22.part12[7]) := by
  let r := V2K14MovingAffine22.part12[7]
  let s := (LargeSpectra.data13.fromTape LargeSpectra.valid13 LargeSpectra.unique13 LargeSpectra.Tape013.bits LargeSpectra.Tape013.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data13.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2919.groups R2919.strict
  · rw [show r.sourceIndex = 2963 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2919.tape R2919.word (masks_on_tape LargeSpectra.data13 LargeSpectra.valid13 LargeSpectra.unique13 LargeSpectra.Tape013.bits LargeSpectra.Tape013.valid) R2919.groups
      R2919.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2919.weights by decide +kernel]
        exact R2919.endpoints_ok) (sorted_of_strict _ R2919.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
