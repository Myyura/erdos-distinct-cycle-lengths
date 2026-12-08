module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3012
public import DistinctCycleLengths.V2K14MidShape081
public import DistinctCycleLengths.V2K14GroupEvidence3013
public import DistinctCycleLengths.V2K14LargeTape132
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence3014
public import DistinctCycleLengths.V2K14MidShape015
public import DistinctCycleLengths.V2K14GroupEvidence3015
public import DistinctCycleLengths.V2K14MidShape077

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3012 : RowHistogram (V2K14MovingAffine23.part8[4]) := by
  let r := V2K14MovingAffine23.part8[4]
  let s := MidSpectra.shape81
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3012.groups R3012.strict
  · rw [show r.sourceIndex = 3056 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R3012.tape R3012.word (explicit_masks _) R3012.groups
      R3012.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3012.weights by decide +kernel]
        exact R3012.endpoints_ok) (sorted_of_strict _ R3012.strict)

theorem row3013 : RowHistogram (V2K14MovingAffine23.part8[5]) := by
  let r := V2K14MovingAffine23.part8[5]
  let s := (LargeSpectra.data132.fromTape LargeSpectra.valid132 LargeSpectra.unique132 LargeSpectra.Tape132.bits LargeSpectra.Tape132.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data132.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3013.groups R3013.strict
  · rw [show r.sourceIndex = 3057 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3013.tape R3013.word (masks_on_tape LargeSpectra.data132 LargeSpectra.valid132 LargeSpectra.unique132 LargeSpectra.Tape132.bits LargeSpectra.Tape132.valid) R3013.groups
      R3013.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3013.weights by decide +kernel]
        exact R3013.endpoints_ok) (sorted_of_strict _ R3013.strict)

theorem row3014 : RowHistogram (V2K14MovingAffine23.part8[6]) := by
  let r := V2K14MovingAffine23.part8[6]
  let s := MidSpectra.shape15
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3014.groups R3014.strict
  · rw [show r.sourceIndex = 3058 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R3014.tape R3014.word (explicit_masks _) R3014.groups
      R3014.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3014.weights by decide +kernel]
        exact R3014.endpoints_ok) (sorted_of_strict _ R3014.strict)

theorem row3015 : RowHistogram (V2K14MovingAffine23.part8[7]) := by
  let r := V2K14MovingAffine23.part8[7]
  let s := MidSpectra.shape77
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3015.groups R3015.strict
  · rw [show r.sourceIndex = 3059 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R3015.tape R3015.word (explicit_masks _) R3015.groups
      R3015.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3015.weights by decide +kernel]
        exact R3015.endpoints_ok) (sorted_of_strict _ R3015.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
