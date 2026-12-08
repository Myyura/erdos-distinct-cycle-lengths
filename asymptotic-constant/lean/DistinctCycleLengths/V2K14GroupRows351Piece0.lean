module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2808
public import DistinctCycleLengths.V2K14LargeTape195
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2809
public import DistinctCycleLengths.V2K14LargeTape364
public import DistinctCycleLengths.V2K14GroupReport2809
public import DistinctCycleLengths.V2K14GroupEvidence2810
public import DistinctCycleLengths.V2K14MidShape128
public import DistinctCycleLengths.V2K14GroupEvidence2811
public import DistinctCycleLengths.V2K14LargeTape186

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2808 : RowHistogram (V2K14MovingAffine21.part15[0]) := by
  let r := V2K14MovingAffine21.part15[0]
  let s := (LargeSpectra.data195.fromTape LargeSpectra.valid195 LargeSpectra.unique195 LargeSpectra.Tape195.bits LargeSpectra.Tape195.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data195.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2808.groups R2808.strict
  · rw [show r.sourceIndex = 2852 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2808.tape R2808.word (masks_on_tape LargeSpectra.data195 LargeSpectra.valid195 LargeSpectra.unique195 LargeSpectra.Tape195.bits LargeSpectra.Tape195.valid) R2808.groups
      R2808.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2808.weights by decide +kernel]
        exact R2808.endpoints_ok) (sorted_of_strict _ R2808.strict)

theorem row2809 : RowHistogram (V2K14MovingAffine21.part15[1]) := by
  let r := V2K14MovingAffine21.part15[1]
  let s := (LargeSpectra.data364.fromTape LargeSpectra.valid364 LargeSpectra.unique364 LargeSpectra.Tape364.bits LargeSpectra.Tape364.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data364.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2809.groups R2809.strict
  · rw [show r.sourceIndex = 2853 by decide +kernel]
    exact R2809.catalogue_report
  · exact physical_grouped r s.data.masks 8192 R2809.tape R2809.word (masks_on_tape LargeSpectra.data364 LargeSpectra.valid364 LargeSpectra.unique364 LargeSpectra.Tape364.bits LargeSpectra.Tape364.valid) R2809.groups
      R2809.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2809.weights by decide +kernel]
        exact R2809.endpoints_ok) (sorted_of_strict _ R2809.strict)

theorem row2810 : RowHistogram (V2K14MovingAffine21.part15[2]) := by
  let r := V2K14MovingAffine21.part15[2]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2810.groups R2810.strict
  · rw [show r.sourceIndex = 2854 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2810.tape R2810.word (explicit_masks _) R2810.groups
      R2810.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2810.weights by decide +kernel]
        exact R2810.endpoints_ok) (sorted_of_strict _ R2810.strict)

theorem row2811 : RowHistogram (V2K14MovingAffine21.part15[3]) := by
  let r := V2K14MovingAffine21.part15[3]
  let s := (LargeSpectra.data186.fromTape LargeSpectra.valid186 LargeSpectra.unique186 LargeSpectra.Tape186.bits LargeSpectra.Tape186.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data186.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2811.groups R2811.strict
  · rw [show r.sourceIndex = 2855 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2811.tape R2811.word (masks_on_tape LargeSpectra.data186 LargeSpectra.valid186 LargeSpectra.unique186 LargeSpectra.Tape186.bits LargeSpectra.Tape186.valid) R2811.groups
      R2811.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2811.weights by decide +kernel]
        exact R2811.endpoints_ok) (sorted_of_strict _ R2811.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
