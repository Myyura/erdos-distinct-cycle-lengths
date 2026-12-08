module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2812
public import DistinctCycleLengths.V2K14LargeTape004
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2813
public import DistinctCycleLengths.V2K14LargeTape348
public import DistinctCycleLengths.V2K14GroupReport2813
public import DistinctCycleLengths.V2K14GroupEvidence2814
public import DistinctCycleLengths.V2K14LargeTape372
public import DistinctCycleLengths.V2K14GroupReport2814
public import DistinctCycleLengths.V2K14GroupEvidence2815
public import DistinctCycleLengths.V2K14LargeTape315
public import DistinctCycleLengths.V2K14GroupReport2815

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2812 : RowHistogram (V2K14MovingAffine21.part15[4]) := by
  let r := V2K14MovingAffine21.part15[4]
  let s := (LargeSpectra.data4.fromTape LargeSpectra.valid4 LargeSpectra.unique4 LargeSpectra.Tape004.bits LargeSpectra.Tape004.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data4.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2812.groups R2812.strict
  · rw [show r.sourceIndex = 2856 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2812.tape R2812.word (masks_on_tape LargeSpectra.data4 LargeSpectra.valid4 LargeSpectra.unique4 LargeSpectra.Tape004.bits LargeSpectra.Tape004.valid) R2812.groups
      R2812.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2812.weights by decide +kernel]
        exact R2812.endpoints_ok) (sorted_of_strict _ R2812.strict)

theorem row2813 : RowHistogram (V2K14MovingAffine21.part15[5]) := by
  let r := V2K14MovingAffine21.part15[5]
  let s := (LargeSpectra.data348.fromTape LargeSpectra.valid348 LargeSpectra.unique348 LargeSpectra.Tape348.bits LargeSpectra.Tape348.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data348.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2813.groups R2813.strict
  · rw [show r.sourceIndex = 2857 by decide +kernel]
    exact R2813.catalogue_report
  · exact physical_grouped r s.data.masks 4096 R2813.tape R2813.word (masks_on_tape LargeSpectra.data348 LargeSpectra.valid348 LargeSpectra.unique348 LargeSpectra.Tape348.bits LargeSpectra.Tape348.valid) R2813.groups
      R2813.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2813.weights by decide +kernel]
        exact R2813.endpoints_ok) (sorted_of_strict _ R2813.strict)

theorem row2814 : RowHistogram (V2K14MovingAffine21.part15[6]) := by
  let r := V2K14MovingAffine21.part15[6]
  let s := (LargeSpectra.data372.fromTape LargeSpectra.valid372 LargeSpectra.unique372 LargeSpectra.Tape372.bits LargeSpectra.Tape372.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data372.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2814.groups R2814.strict
  · rw [show r.sourceIndex = 2858 by decide +kernel]
    exact R2814.catalogue_report
  · exact physical_grouped r s.data.masks 16384 R2814.tape R2814.word (masks_on_tape LargeSpectra.data372 LargeSpectra.valid372 LargeSpectra.unique372 LargeSpectra.Tape372.bits LargeSpectra.Tape372.valid) R2814.groups
      R2814.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2814.weights by decide +kernel]
        exact R2814.endpoints_ok) (sorted_of_strict _ R2814.strict)

theorem row2815 : RowHistogram (V2K14MovingAffine21.part15[7]) := by
  let r := V2K14MovingAffine21.part15[7]
  let s := (LargeSpectra.data315.fromTape LargeSpectra.valid315 LargeSpectra.unique315 LargeSpectra.Tape315.bits LargeSpectra.Tape315.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data315.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2815.groups R2815.strict
  · rw [show r.sourceIndex = 2859 by decide +kernel]
    exact R2815.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2815.tape R2815.word (masks_on_tape LargeSpectra.data315 LargeSpectra.valid315 LargeSpectra.unique315 LargeSpectra.Tape315.bits LargeSpectra.Tape315.valid) R2815.groups
      R2815.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2815.weights by decide +kernel]
        exact R2815.endpoints_ok) (sorted_of_strict _ R2815.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
