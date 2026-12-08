module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2904
public import DistinctCycleLengths.V2K14LargeTape326
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2904
public import DistinctCycleLengths.V2K14GroupEvidence2905
public import DistinctCycleLengths.V2K14LargeTape290
public import DistinctCycleLengths.V2K14GroupReport2905
public import DistinctCycleLengths.V2K14GroupEvidence2906
public import DistinctCycleLengths.V2K14LargeTape028
public import DistinctCycleLengths.V2K14GroupEvidence2907
public import DistinctCycleLengths.V2K14LargeTape267
public import DistinctCycleLengths.V2K14GroupReport2907

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2904 : RowHistogram (V2K14MovingAffine22.part11[0]) := by
  let r := V2K14MovingAffine22.part11[0]
  let s := (LargeSpectra.data326.fromTape LargeSpectra.valid326 LargeSpectra.unique326 LargeSpectra.Tape326.bits LargeSpectra.Tape326.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data326.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2904.groups R2904.strict
  · rw [show r.sourceIndex = 2948 by decide +kernel]
    exact R2904.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2904.tape R2904.word (masks_on_tape LargeSpectra.data326 LargeSpectra.valid326 LargeSpectra.unique326 LargeSpectra.Tape326.bits LargeSpectra.Tape326.valid) R2904.groups
      R2904.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2904.weights by decide +kernel]
        exact R2904.endpoints_ok) (sorted_of_strict _ R2904.strict)

theorem row2905 : RowHistogram (V2K14MovingAffine22.part11[1]) := by
  let r := V2K14MovingAffine22.part11[1]
  let s := (LargeSpectra.data290.fromTape LargeSpectra.valid290 LargeSpectra.unique290 LargeSpectra.Tape290.bits LargeSpectra.Tape290.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data290.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2905.groups R2905.strict
  · rw [show r.sourceIndex = 2949 by decide +kernel]
    exact R2905.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2905.tape R2905.word (masks_on_tape LargeSpectra.data290 LargeSpectra.valid290 LargeSpectra.unique290 LargeSpectra.Tape290.bits LargeSpectra.Tape290.valid) R2905.groups
      R2905.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2905.weights by decide +kernel]
        exact R2905.endpoints_ok) (sorted_of_strict _ R2905.strict)

theorem row2906 : RowHistogram (V2K14MovingAffine22.part11[2]) := by
  let r := V2K14MovingAffine22.part11[2]
  let s := (LargeSpectra.data28.fromTape LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data28.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2906.groups R2906.strict
  · rw [show r.sourceIndex = 2950 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2906.tape R2906.word (masks_on_tape LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R2906.groups
      R2906.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2906.weights by decide +kernel]
        exact R2906.endpoints_ok) (sorted_of_strict _ R2906.strict)

theorem row2907 : RowHistogram (V2K14MovingAffine22.part11[3]) := by
  let r := V2K14MovingAffine22.part11[3]
  let s := (LargeSpectra.data267.fromTape LargeSpectra.valid267 LargeSpectra.unique267 LargeSpectra.Tape267.bits LargeSpectra.Tape267.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data267.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2907.groups R2907.strict
  · rw [show r.sourceIndex = 2951 by decide +kernel]
    exact R2907.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2907.tape R2907.word (masks_on_tape LargeSpectra.data267 LargeSpectra.valid267 LargeSpectra.unique267 LargeSpectra.Tape267.bits LargeSpectra.Tape267.valid) R2907.groups
      R2907.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2907.weights by decide +kernel]
        exact R2907.endpoints_ok) (sorted_of_strict _ R2907.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
