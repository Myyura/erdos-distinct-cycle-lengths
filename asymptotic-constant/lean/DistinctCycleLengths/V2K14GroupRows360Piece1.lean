module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2884
public import DistinctCycleLengths.V2K14LargeTape241
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2884
public import DistinctCycleLengths.V2K14GroupEvidence2885
public import DistinctCycleLengths.V2K14LargeTape224
public import DistinctCycleLengths.V2K14GroupReport2885
public import DistinctCycleLengths.V2K14GroupEvidence2886
public import DistinctCycleLengths.V2K14LargeTape179
public import DistinctCycleLengths.V2K14GroupEvidence2887
public import DistinctCycleLengths.V2K14LargeTape385
public import DistinctCycleLengths.V2K14GroupReport2887

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2884 : RowHistogram (V2K14MovingAffine22.part8[4]) := by
  let r := V2K14MovingAffine22.part8[4]
  let s := (LargeSpectra.data241.fromTape LargeSpectra.valid241 LargeSpectra.unique241 LargeSpectra.Tape241.bits LargeSpectra.Tape241.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data241.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2884.groups R2884.strict
  · rw [show r.sourceIndex = 2928 by decide +kernel]
    exact R2884.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2884.tape R2884.word (masks_on_tape LargeSpectra.data241 LargeSpectra.valid241 LargeSpectra.unique241 LargeSpectra.Tape241.bits LargeSpectra.Tape241.valid) R2884.groups
      R2884.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2884.weights by decide +kernel]
        exact R2884.endpoints_ok) (sorted_of_strict _ R2884.strict)

theorem row2885 : RowHistogram (V2K14MovingAffine22.part8[5]) := by
  let r := V2K14MovingAffine22.part8[5]
  let s := (LargeSpectra.data224.fromTape LargeSpectra.valid224 LargeSpectra.unique224 LargeSpectra.Tape224.bits LargeSpectra.Tape224.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data224.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2885.groups R2885.strict
  · rw [show r.sourceIndex = 2929 by decide +kernel]
    exact R2885.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2885.tape R2885.word (masks_on_tape LargeSpectra.data224 LargeSpectra.valid224 LargeSpectra.unique224 LargeSpectra.Tape224.bits LargeSpectra.Tape224.valid) R2885.groups
      R2885.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2885.weights by decide +kernel]
        exact R2885.endpoints_ok) (sorted_of_strict _ R2885.strict)

theorem row2886 : RowHistogram (V2K14MovingAffine22.part8[6]) := by
  let r := V2K14MovingAffine22.part8[6]
  let s := (LargeSpectra.data179.fromTape LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data179.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2886.groups R2886.strict
  · rw [show r.sourceIndex = 2930 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2886.tape R2886.word (masks_on_tape LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2886.groups
      R2886.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2886.weights by decide +kernel]
        exact R2886.endpoints_ok) (sorted_of_strict _ R2886.strict)

theorem row2887 : RowHistogram (V2K14MovingAffine22.part8[7]) := by
  let r := V2K14MovingAffine22.part8[7]
  let s := (LargeSpectra.data385.fromTape LargeSpectra.valid385 LargeSpectra.unique385 LargeSpectra.Tape385.bits LargeSpectra.Tape385.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data385.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2887.groups R2887.strict
  · rw [show r.sourceIndex = 2931 by decide +kernel]
    exact R2887.catalogue_report
  · exact physical_grouped r s.data.masks 16384 R2887.tape R2887.word (masks_on_tape LargeSpectra.data385 LargeSpectra.valid385 LargeSpectra.unique385 LargeSpectra.Tape385.bits LargeSpectra.Tape385.valid) R2887.groups
      R2887.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2887.weights by decide +kernel]
        exact R2887.endpoints_ok) (sorted_of_strict _ R2887.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
