module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3028
public import DistinctCycleLengths.V2K14LargeTape377
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport3028
public import DistinctCycleLengths.V2K14GroupEvidence3029
public import DistinctCycleLengths.V2K14LargeTape165
public import DistinctCycleLengths.V2K14GroupEvidence3030
public import DistinctCycleLengths.V2K14MidShape121
public import DistinctCycleLengths.V2K14GroupEvidence3031
public import DistinctCycleLengths.V2K14MidShape062

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3028 : RowHistogram (V2K14MovingAffine23.part10[4]) := by
  let r := V2K14MovingAffine23.part10[4]
  let s := (LargeSpectra.data377.fromTape LargeSpectra.valid377 LargeSpectra.unique377 LargeSpectra.Tape377.bits LargeSpectra.Tape377.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data377.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3028.groups R3028.strict
  · rw [show r.sourceIndex = 3072 by decide +kernel]
    exact R3028.catalogue_report
  · exact physical_grouped r s.data.masks 16384 R3028.tape R3028.word (masks_on_tape LargeSpectra.data377 LargeSpectra.valid377 LargeSpectra.unique377 LargeSpectra.Tape377.bits LargeSpectra.Tape377.valid) R3028.groups
      R3028.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3028.weights by decide +kernel]
        exact R3028.endpoints_ok) (sorted_of_strict _ R3028.strict)

theorem row3029 : RowHistogram (V2K14MovingAffine23.part10[5]) := by
  let r := V2K14MovingAffine23.part10[5]
  let s := (LargeSpectra.data165.fromTape LargeSpectra.valid165 LargeSpectra.unique165 LargeSpectra.Tape165.bits LargeSpectra.Tape165.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data165.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3029.groups R3029.strict
  · rw [show r.sourceIndex = 3073 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3029.tape R3029.word (masks_on_tape LargeSpectra.data165 LargeSpectra.valid165 LargeSpectra.unique165 LargeSpectra.Tape165.bits LargeSpectra.Tape165.valid) R3029.groups
      R3029.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3029.weights by decide +kernel]
        exact R3029.endpoints_ok) (sorted_of_strict _ R3029.strict)

theorem row3030 : RowHistogram (V2K14MovingAffine23.part10[6]) := by
  let r := V2K14MovingAffine23.part10[6]
  let s := MidSpectra.shape121
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3030.groups R3030.strict
  · rw [show r.sourceIndex = 3074 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R3030.tape R3030.word (explicit_masks _) R3030.groups
      R3030.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3030.weights by decide +kernel]
        exact R3030.endpoints_ok) (sorted_of_strict _ R3030.strict)

theorem row3031 : RowHistogram (V2K14MovingAffine23.part10[7]) := by
  let r := V2K14MovingAffine23.part10[7]
  let s := MidSpectra.shape62
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3031.groups R3031.strict
  · rw [show r.sourceIndex = 3075 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R3031.tape R3031.word (explicit_masks _) R3031.groups
      R3031.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3031.weights by decide +kernel]
        exact R3031.endpoints_ok) (sorted_of_strict _ R3031.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
