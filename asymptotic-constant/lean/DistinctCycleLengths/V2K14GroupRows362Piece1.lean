module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2900
public import DistinctCycleLengths.V2K14MidShape032
public import DistinctCycleLengths.V2K14GroupEvidence2901
public import DistinctCycleLengths.V2K14MidShape024
public import DistinctCycleLengths.V2K14GroupEvidence2902
public import DistinctCycleLengths.V2K14LargeTape131
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2903
public import DistinctCycleLengths.V2K14LargeTape334
public import DistinctCycleLengths.V2K14GroupReport2903

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2900 : RowHistogram (V2K14MovingAffine22.part10[4]) := by
  let r := V2K14MovingAffine22.part10[4]
  let s := MidSpectra.shape32
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2900.groups R2900.strict
  · rw [show r.sourceIndex = 2944 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R2900.tape R2900.word (explicit_masks _) R2900.groups
      R2900.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2900.weights by decide +kernel]
        exact R2900.endpoints_ok) (sorted_of_strict _ R2900.strict)

theorem row2901 : RowHistogram (V2K14MovingAffine22.part10[5]) := by
  let r := V2K14MovingAffine22.part10[5]
  let s := MidSpectra.shape24
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2901.groups R2901.strict
  · rw [show r.sourceIndex = 2945 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 95 R2901.tape R2901.word (explicit_masks _) R2901.groups
      R2901.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2901.weights by decide +kernel]
        exact R2901.endpoints_ok) (sorted_of_strict _ R2901.strict)

theorem row2902 : RowHistogram (V2K14MovingAffine22.part10[6]) := by
  let r := V2K14MovingAffine22.part10[6]
  let s := (LargeSpectra.data131.fromTape LargeSpectra.valid131 LargeSpectra.unique131 LargeSpectra.Tape131.bits LargeSpectra.Tape131.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data131.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2902.groups R2902.strict
  · rw [show r.sourceIndex = 2946 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2902.tape R2902.word (masks_on_tape LargeSpectra.data131 LargeSpectra.valid131 LargeSpectra.unique131 LargeSpectra.Tape131.bits LargeSpectra.Tape131.valid) R2902.groups
      R2902.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2902.weights by decide +kernel]
        exact R2902.endpoints_ok) (sorted_of_strict _ R2902.strict)

theorem row2903 : RowHistogram (V2K14MovingAffine22.part10[7]) := by
  let r := V2K14MovingAffine22.part10[7]
  let s := (LargeSpectra.data334.fromTape LargeSpectra.valid334 LargeSpectra.unique334 LargeSpectra.Tape334.bits LargeSpectra.Tape334.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data334.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2903.groups R2903.strict
  · rw [show r.sourceIndex = 2947 by decide +kernel]
    exact R2903.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2903.tape R2903.word (masks_on_tape LargeSpectra.data334 LargeSpectra.valid334 LargeSpectra.unique334 LargeSpectra.Tape334.bits LargeSpectra.Tape334.valid) R2903.groups
      R2903.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2903.weights by decide +kernel]
        exact R2903.endpoints_ok) (sorted_of_strict _ R2903.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
