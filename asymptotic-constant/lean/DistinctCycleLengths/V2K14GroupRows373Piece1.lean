module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2988
public import DistinctCycleLengths.V2K14LargeTape068
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2989
public import DistinctCycleLengths.V2K14LargeTape277
public import DistinctCycleLengths.V2K14GroupReport2989
public import DistinctCycleLengths.V2K14GroupEvidence2990
public import DistinctCycleLengths.V2K14MidShape118
public import DistinctCycleLengths.V2K14GroupEvidence2991
public import DistinctCycleLengths.V2K14MidShape087

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2988 : RowHistogram (V2K14MovingAffine23.part5[4]) := by
  let r := V2K14MovingAffine23.part5[4]
  let s := (LargeSpectra.data68.fromTape LargeSpectra.valid68 LargeSpectra.unique68 LargeSpectra.Tape068.bits LargeSpectra.Tape068.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data68.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2988.groups R2988.strict
  · rw [show r.sourceIndex = 3032 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2988.tape R2988.word (masks_on_tape LargeSpectra.data68 LargeSpectra.valid68 LargeSpectra.unique68 LargeSpectra.Tape068.bits LargeSpectra.Tape068.valid) R2988.groups
      R2988.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2988.weights by decide +kernel]
        exact R2988.endpoints_ok) (sorted_of_strict _ R2988.strict)

theorem row2989 : RowHistogram (V2K14MovingAffine23.part5[5]) := by
  let r := V2K14MovingAffine23.part5[5]
  let s := (LargeSpectra.data277.fromTape LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data277.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2989.groups R2989.strict
  · rw [show r.sourceIndex = 3033 by decide +kernel]
    exact R2989.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2989.tape R2989.word (masks_on_tape LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R2989.groups
      R2989.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2989.weights by decide +kernel]
        exact R2989.endpoints_ok) (sorted_of_strict _ R2989.strict)

theorem row2990 : RowHistogram (V2K14MovingAffine23.part5[6]) := by
  let r := V2K14MovingAffine23.part5[6]
  let s := MidSpectra.shape118
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2990.groups R2990.strict
  · rw [show r.sourceIndex = 3034 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2990.tape R2990.word (explicit_masks _) R2990.groups
      R2990.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2990.weights by decide +kernel]
        exact R2990.endpoints_ok) (sorted_of_strict _ R2990.strict)

theorem row2991 : RowHistogram (V2K14MovingAffine23.part5[7]) := by
  let r := V2K14MovingAffine23.part5[7]
  let s := MidSpectra.shape87
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2991.groups R2991.strict
  · rw [show r.sourceIndex = 3035 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2991.tape R2991.word (explicit_masks _) R2991.groups
      R2991.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2991.weights by decide +kernel]
        exact R2991.endpoints_ok) (sorted_of_strict _ R2991.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
