module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3020
public import DistinctCycleLengths.V2K14MidShape010
public import DistinctCycleLengths.V2K14GroupEvidence3021
public import DistinctCycleLengths.V2K14LargeTape010
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence3022
public import DistinctCycleLengths.V2K14MidShape018
public import DistinctCycleLengths.V2K14GroupEvidence3023
public import DistinctCycleLengths.V2K14MidShape044

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3020 : RowHistogram (V2K14MovingAffine23.part9[4]) := by
  let r := V2K14MovingAffine23.part9[4]
  let s := MidSpectra.shape10
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3020.groups R3020.strict
  · rw [show r.sourceIndex = 3064 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R3020.tape R3020.word (explicit_masks _) R3020.groups
      R3020.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3020.weights by decide +kernel]
        exact R3020.endpoints_ok) (sorted_of_strict _ R3020.strict)

theorem row3021 : RowHistogram (V2K14MovingAffine23.part9[5]) := by
  let r := V2K14MovingAffine23.part9[5]
  let s := (LargeSpectra.data10.fromTape LargeSpectra.valid10 LargeSpectra.unique10 LargeSpectra.Tape010.bits LargeSpectra.Tape010.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data10.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3021.groups R3021.strict
  · rw [show r.sourceIndex = 3065 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R3021.tape R3021.word (masks_on_tape LargeSpectra.data10 LargeSpectra.valid10 LargeSpectra.unique10 LargeSpectra.Tape010.bits LargeSpectra.Tape010.valid) R3021.groups
      R3021.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3021.weights by decide +kernel]
        exact R3021.endpoints_ok) (sorted_of_strict _ R3021.strict)

theorem row3022 : RowHistogram (V2K14MovingAffine23.part9[6]) := by
  let r := V2K14MovingAffine23.part9[6]
  let s := MidSpectra.shape18
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3022.groups R3022.strict
  · rw [show r.sourceIndex = 3066 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R3022.tape R3022.word (explicit_masks _) R3022.groups
      R3022.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3022.weights by decide +kernel]
        exact R3022.endpoints_ok) (sorted_of_strict _ R3022.strict)

theorem row3023 : RowHistogram (V2K14MovingAffine23.part9[7]) := by
  let r := V2K14MovingAffine23.part9[7]
  let s := MidSpectra.shape44
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3023.groups R3023.strict
  · rw [show r.sourceIndex = 3067 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R3023.tape R3023.word (explicit_masks _) R3023.groups
      R3023.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3023.weights by decide +kernel]
        exact R3023.endpoints_ok) (sorted_of_strict _ R3023.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
