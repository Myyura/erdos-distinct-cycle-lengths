module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2876
public import DistinctCycleLengths.V2K14LargeTape155
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2877
public import DistinctCycleLengths.V2K14LargeTape058
public import DistinctCycleLengths.V2K14GroupEvidence2878
public import DistinctCycleLengths.V2K14LargeTape153
public import DistinctCycleLengths.V2K14GroupEvidence2879
public import DistinctCycleLengths.V2K14MidShape102

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2876 : RowHistogram (V2K14MovingAffine22.part7[4]) := by
  let r := V2K14MovingAffine22.part7[4]
  let s := (LargeSpectra.data155.fromTape LargeSpectra.valid155 LargeSpectra.unique155 LargeSpectra.Tape155.bits LargeSpectra.Tape155.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data155.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2876.groups R2876.strict
  · rw [show r.sourceIndex = 2920 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2876.tape R2876.word (masks_on_tape LargeSpectra.data155 LargeSpectra.valid155 LargeSpectra.unique155 LargeSpectra.Tape155.bits LargeSpectra.Tape155.valid) R2876.groups
      R2876.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2876.weights by decide +kernel]
        exact R2876.endpoints_ok) (sorted_of_strict _ R2876.strict)

theorem row2877 : RowHistogram (V2K14MovingAffine22.part7[5]) := by
  let r := V2K14MovingAffine22.part7[5]
  let s := (LargeSpectra.data58.fromTape LargeSpectra.valid58 LargeSpectra.unique58 LargeSpectra.Tape058.bits LargeSpectra.Tape058.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data58.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2877.groups R2877.strict
  · rw [show r.sourceIndex = 2921 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2877.tape R2877.word (masks_on_tape LargeSpectra.data58 LargeSpectra.valid58 LargeSpectra.unique58 LargeSpectra.Tape058.bits LargeSpectra.Tape058.valid) R2877.groups
      R2877.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2877.weights by decide +kernel]
        exact R2877.endpoints_ok) (sorted_of_strict _ R2877.strict)

theorem row2878 : RowHistogram (V2K14MovingAffine22.part7[6]) := by
  let r := V2K14MovingAffine22.part7[6]
  let s := (LargeSpectra.data153.fromTape LargeSpectra.valid153 LargeSpectra.unique153 LargeSpectra.Tape153.bits LargeSpectra.Tape153.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data153.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2878.groups R2878.strict
  · rw [show r.sourceIndex = 2922 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2878.tape R2878.word (masks_on_tape LargeSpectra.data153 LargeSpectra.valid153 LargeSpectra.unique153 LargeSpectra.Tape153.bits LargeSpectra.Tape153.valid) R2878.groups
      R2878.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2878.weights by decide +kernel]
        exact R2878.endpoints_ok) (sorted_of_strict _ R2878.strict)

theorem row2879 : RowHistogram (V2K14MovingAffine22.part7[7]) := by
  let r := V2K14MovingAffine22.part7[7]
  let s := MidSpectra.shape102
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2879.groups R2879.strict
  · rw [show r.sourceIndex = 2923 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 192 R2879.tape R2879.word (explicit_masks _) R2879.groups
      R2879.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2879.weights by decide +kernel]
        exact R2879.endpoints_ok) (sorted_of_strict _ R2879.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
