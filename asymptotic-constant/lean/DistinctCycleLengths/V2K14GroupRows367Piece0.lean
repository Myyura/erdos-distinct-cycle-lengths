module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2936
public import DistinctCycleLengths.V2K14MidShape098
public import DistinctCycleLengths.V2K14GroupEvidence2937
public import DistinctCycleLengths.V2K14LargeTape367
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2937
public import DistinctCycleLengths.V2K14GroupEvidence2938
public import DistinctCycleLengths.V2K14MidShape086
public import DistinctCycleLengths.V2K14GroupEvidence2939
public import DistinctCycleLengths.V2K14MidShape006

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2936 : RowHistogram (V2K14MovingAffine22.part15[0]) := by
  let r := V2K14MovingAffine22.part15[0]
  let s := MidSpectra.shape98
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2936.groups R2936.strict
  · rw [show r.sourceIndex = 2980 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2936.tape R2936.word (explicit_masks _) R2936.groups
      R2936.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2936.weights by decide +kernel]
        exact R2936.endpoints_ok) (sorted_of_strict _ R2936.strict)

theorem row2937 : RowHistogram (V2K14MovingAffine22.part15[1]) := by
  let r := V2K14MovingAffine22.part15[1]
  let s := (LargeSpectra.data367.fromTape LargeSpectra.valid367 LargeSpectra.unique367 LargeSpectra.Tape367.bits LargeSpectra.Tape367.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data367.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2937.groups R2937.strict
  · rw [show r.sourceIndex = 2981 by decide +kernel]
    exact R2937.catalogue_report
  · exact physical_grouped r s.data.masks 16384 R2937.tape R2937.word (masks_on_tape LargeSpectra.data367 LargeSpectra.valid367 LargeSpectra.unique367 LargeSpectra.Tape367.bits LargeSpectra.Tape367.valid) R2937.groups
      R2937.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2937.weights by decide +kernel]
        exact R2937.endpoints_ok) (sorted_of_strict _ R2937.strict)

theorem row2938 : RowHistogram (V2K14MovingAffine22.part15[2]) := by
  let r := V2K14MovingAffine22.part15[2]
  let s := MidSpectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2938.groups R2938.strict
  · rw [show r.sourceIndex = 2982 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 204 R2938.tape R2938.word (explicit_masks _) R2938.groups
      R2938.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2938.weights by decide +kernel]
        exact R2938.endpoints_ok) (sorted_of_strict _ R2938.strict)

theorem row2939 : RowHistogram (V2K14MovingAffine22.part15[3]) := by
  let r := V2K14MovingAffine22.part15[3]
  let s := MidSpectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2939.groups R2939.strict
  · rw [show r.sourceIndex = 2983 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2939.tape R2939.word (explicit_masks _) R2939.groups
      R2939.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2939.weights by decide +kernel]
        exact R2939.endpoints_ok) (sorted_of_strict _ R2939.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
