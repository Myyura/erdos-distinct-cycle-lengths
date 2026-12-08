module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2920
public import DistinctCycleLengths.V2K14LargeTape213
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2921
public import DistinctCycleLengths.V2K14LargeTape235
public import DistinctCycleLengths.V2K14GroupReport2921
public import DistinctCycleLengths.V2K14GroupEvidence2922
public import DistinctCycleLengths.V2K14LargeTape274
public import DistinctCycleLengths.V2K14GroupReport2922
public import DistinctCycleLengths.V2K14GroupEvidence2923
public import DistinctCycleLengths.V2K14LargeTape160

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2920 : RowHistogram (V2K14MovingAffine22.part13[0]) := by
  let r := V2K14MovingAffine22.part13[0]
  let s := (LargeSpectra.data213.fromTape LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data213.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2920.groups R2920.strict
  · rw [show r.sourceIndex = 2964 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2920.tape R2920.word (masks_on_tape LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R2920.groups
      R2920.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2920.weights by decide +kernel]
        exact R2920.endpoints_ok) (sorted_of_strict _ R2920.strict)

theorem row2921 : RowHistogram (V2K14MovingAffine22.part13[1]) := by
  let r := V2K14MovingAffine22.part13[1]
  let s := (LargeSpectra.data235.fromTape LargeSpectra.valid235 LargeSpectra.unique235 LargeSpectra.Tape235.bits LargeSpectra.Tape235.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data235.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2921.groups R2921.strict
  · rw [show r.sourceIndex = 2965 by decide +kernel]
    exact R2921.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2921.tape R2921.word (masks_on_tape LargeSpectra.data235 LargeSpectra.valid235 LargeSpectra.unique235 LargeSpectra.Tape235.bits LargeSpectra.Tape235.valid) R2921.groups
      R2921.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2921.weights by decide +kernel]
        exact R2921.endpoints_ok) (sorted_of_strict _ R2921.strict)

theorem row2922 : RowHistogram (V2K14MovingAffine22.part13[2]) := by
  let r := V2K14MovingAffine22.part13[2]
  let s := (LargeSpectra.data274.fromTape LargeSpectra.valid274 LargeSpectra.unique274 LargeSpectra.Tape274.bits LargeSpectra.Tape274.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data274.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2922.groups R2922.strict
  · rw [show r.sourceIndex = 2966 by decide +kernel]
    exact R2922.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2922.tape R2922.word (masks_on_tape LargeSpectra.data274 LargeSpectra.valid274 LargeSpectra.unique274 LargeSpectra.Tape274.bits LargeSpectra.Tape274.valid) R2922.groups
      R2922.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2922.weights by decide +kernel]
        exact R2922.endpoints_ok) (sorted_of_strict _ R2922.strict)

theorem row2923 : RowHistogram (V2K14MovingAffine22.part13[3]) := by
  let r := V2K14MovingAffine22.part13[3]
  let s := (LargeSpectra.data160.fromTape LargeSpectra.valid160 LargeSpectra.unique160 LargeSpectra.Tape160.bits LargeSpectra.Tape160.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data160.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2923.groups R2923.strict
  · rw [show r.sourceIndex = 2967 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2923.tape R2923.word (masks_on_tape LargeSpectra.data160 LargeSpectra.valid160 LargeSpectra.unique160 LargeSpectra.Tape160.bits LargeSpectra.Tape160.valid) R2923.groups
      R2923.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2923.weights by decide +kernel]
        exact R2923.endpoints_ok) (sorted_of_strict _ R2923.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
