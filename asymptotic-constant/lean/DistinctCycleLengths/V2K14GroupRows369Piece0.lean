module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2952
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence2953
public import DistinctCycleLengths.V2K14LargeTape194
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2954
public import DistinctCycleLengths.V2K14MidShape075
public import DistinctCycleLengths.V2K14GroupEvidence2955
public import DistinctCycleLengths.V2K14MidShape034

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2952 : RowHistogram (V2K14MovingAffine23.part1[0]) := by
  let r := V2K14MovingAffine23.part1[0]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2952.groups R2952.strict
  · rw [show r.sourceIndex = 2996 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2952.tape R2952.word (explicit_masks _) R2952.groups
      R2952.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2952.weights by decide +kernel]
        exact R2952.endpoints_ok) (sorted_of_strict _ R2952.strict)

theorem row2953 : RowHistogram (V2K14MovingAffine23.part1[1]) := by
  let r := V2K14MovingAffine23.part1[1]
  let s := (LargeSpectra.data194.fromTape LargeSpectra.valid194 LargeSpectra.unique194 LargeSpectra.Tape194.bits LargeSpectra.Tape194.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data194.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2953.groups R2953.strict
  · rw [show r.sourceIndex = 2997 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2953.tape R2953.word (masks_on_tape LargeSpectra.data194 LargeSpectra.valid194 LargeSpectra.unique194 LargeSpectra.Tape194.bits LargeSpectra.Tape194.valid) R2953.groups
      R2953.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2953.weights by decide +kernel]
        exact R2953.endpoints_ok) (sorted_of_strict _ R2953.strict)

theorem row2954 : RowHistogram (V2K14MovingAffine23.part1[2]) := by
  let r := V2K14MovingAffine23.part1[2]
  let s := MidSpectra.shape75
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2954.groups R2954.strict
  · rw [show r.sourceIndex = 2998 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 194 R2954.tape R2954.word (explicit_masks _) R2954.groups
      R2954.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2954.weights by decide +kernel]
        exact R2954.endpoints_ok) (sorted_of_strict _ R2954.strict)

theorem row2955 : RowHistogram (V2K14MovingAffine23.part1[3]) := by
  let r := V2K14MovingAffine23.part1[3]
  let s := MidSpectra.shape34
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2955.groups R2955.strict
  · rw [show r.sourceIndex = 2999 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2955.tape R2955.word (explicit_masks _) R2955.groups
      R2955.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2955.weights by decide +kernel]
        exact R2955.endpoints_ok) (sorted_of_strict _ R2955.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
