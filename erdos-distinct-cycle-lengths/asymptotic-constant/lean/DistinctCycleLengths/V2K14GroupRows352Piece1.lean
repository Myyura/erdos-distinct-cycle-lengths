module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2820
public import DistinctCycleLengths.V2K14LargeTape213
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2821
public import DistinctCycleLengths.V2K14LargeTape314
public import DistinctCycleLengths.V2K14GroupReport2821
public import DistinctCycleLengths.V2K14GroupEvidence2822
public import DistinctCycleLengths.V2K14LargeTape214
public import DistinctCycleLengths.V2K14GroupEvidence2823
public import DistinctCycleLengths.V2K14LargeTape153

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2820 : RowHistogram (V2K14MovingAffine22.part0[4]) := by
  let r := V2K14MovingAffine22.part0[4]
  let s := (LargeSpectra.data213.fromTape LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data213.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2820.groups R2820.strict
  · rw [show r.sourceIndex = 2864 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2820.tape R2820.word (masks_on_tape LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R2820.groups
      R2820.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2820.weights by decide +kernel]
        exact R2820.endpoints_ok) (sorted_of_strict _ R2820.strict)

theorem row2821 : RowHistogram (V2K14MovingAffine22.part0[5]) := by
  let r := V2K14MovingAffine22.part0[5]
  let s := (LargeSpectra.data314.fromTape LargeSpectra.valid314 LargeSpectra.unique314 LargeSpectra.Tape314.bits LargeSpectra.Tape314.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data314.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2821.groups R2821.strict
  · rw [show r.sourceIndex = 2865 by decide +kernel]
    exact R2821.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2821.tape R2821.word (masks_on_tape LargeSpectra.data314 LargeSpectra.valid314 LargeSpectra.unique314 LargeSpectra.Tape314.bits LargeSpectra.Tape314.valid) R2821.groups
      R2821.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2821.weights by decide +kernel]
        exact R2821.endpoints_ok) (sorted_of_strict _ R2821.strict)

theorem row2822 : RowHistogram (V2K14MovingAffine22.part0[6]) := by
  let r := V2K14MovingAffine22.part0[6]
  let s := (LargeSpectra.data214.fromTape LargeSpectra.valid214 LargeSpectra.unique214 LargeSpectra.Tape214.bits LargeSpectra.Tape214.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data214.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2822.groups R2822.strict
  · rw [show r.sourceIndex = 2866 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2822.tape R2822.word (masks_on_tape LargeSpectra.data214 LargeSpectra.valid214 LargeSpectra.unique214 LargeSpectra.Tape214.bits LargeSpectra.Tape214.valid) R2822.groups
      R2822.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2822.weights by decide +kernel]
        exact R2822.endpoints_ok) (sorted_of_strict _ R2822.strict)

theorem row2823 : RowHistogram (V2K14MovingAffine22.part0[7]) := by
  let r := V2K14MovingAffine22.part0[7]
  let s := (LargeSpectra.data153.fromTape LargeSpectra.valid153 LargeSpectra.unique153 LargeSpectra.Tape153.bits LargeSpectra.Tape153.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data153.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2823.groups R2823.strict
  · rw [show r.sourceIndex = 2867 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2823.tape R2823.word (masks_on_tape LargeSpectra.data153 LargeSpectra.valid153 LargeSpectra.unique153 LargeSpectra.Tape153.bits LargeSpectra.Tape153.valid) R2823.groups
      R2823.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2823.weights by decide +kernel]
        exact R2823.endpoints_ok) (sorted_of_strict _ R2823.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
