module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2972
public import DistinctCycleLengths.V2K14LargeTape179
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2973
public import DistinctCycleLengths.V2K14LargeTape226
public import DistinctCycleLengths.V2K14GroupReport2973
public import DistinctCycleLengths.V2K14GroupEvidence2974
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence2975
public import DistinctCycleLengths.V2K14LargeTape277
public import DistinctCycleLengths.V2K14GroupReport2975

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2972 : RowHistogram (V2K14MovingAffine23.part3[4]) := by
  let r := V2K14MovingAffine23.part3[4]
  let s := (LargeSpectra.data179.fromTape LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data179.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2972.groups R2972.strict
  · rw [show r.sourceIndex = 3016 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2972.tape R2972.word (masks_on_tape LargeSpectra.data179 LargeSpectra.valid179 LargeSpectra.unique179 LargeSpectra.Tape179.bits LargeSpectra.Tape179.valid) R2972.groups
      R2972.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2972.weights by decide +kernel]
        exact R2972.endpoints_ok) (sorted_of_strict _ R2972.strict)

theorem row2973 : RowHistogram (V2K14MovingAffine23.part3[5]) := by
  let r := V2K14MovingAffine23.part3[5]
  let s := (LargeSpectra.data226.fromTape LargeSpectra.valid226 LargeSpectra.unique226 LargeSpectra.Tape226.bits LargeSpectra.Tape226.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data226.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2973.groups R2973.strict
  · rw [show r.sourceIndex = 3017 by decide +kernel]
    exact R2973.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2973.tape R2973.word (masks_on_tape LargeSpectra.data226 LargeSpectra.valid226 LargeSpectra.unique226 LargeSpectra.Tape226.bits LargeSpectra.Tape226.valid) R2973.groups
      R2973.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2973.weights by decide +kernel]
        exact R2973.endpoints_ok) (sorted_of_strict _ R2973.strict)

theorem row2974 : RowHistogram (V2K14MovingAffine23.part3[6]) := by
  let r := V2K14MovingAffine23.part3[6]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2974.groups R2974.strict
  · rw [show r.sourceIndex = 3018 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2974.tape R2974.word (explicit_masks _) R2974.groups
      R2974.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R2974.weights by decide +kernel]
        exact R2974.endpoints_ok) (sorted_of_strict _ R2974.strict)

theorem row2975 : RowHistogram (V2K14MovingAffine23.part3[7]) := by
  let r := V2K14MovingAffine23.part3[7]
  let s := (LargeSpectra.data277.fromTape LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data277.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2975.groups R2975.strict
  · rw [show r.sourceIndex = 3019 by decide +kernel]
    exact R2975.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2975.tape R2975.word (masks_on_tape LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R2975.groups
      R2975.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2975.weights by decide +kernel]
        exact R2975.endpoints_ok) (sorted_of_strict _ R2975.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
