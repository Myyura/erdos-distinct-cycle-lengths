module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2848
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence2849
public import DistinctCycleLengths.V2K14LargeTape204
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2850
public import DistinctCycleLengths.V2K14LargeTape312
public import DistinctCycleLengths.V2K14GroupReport2850
public import DistinctCycleLengths.V2K14GroupEvidence2851
public import DistinctCycleLengths.V2K14LargeTape306
public import DistinctCycleLengths.V2K14GroupReport2851

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2848 : RowHistogram (V2K14MovingAffine22.part4[0]) := by
  let r := V2K14MovingAffine22.part4[0]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2848.groups R2848.strict
  · rw [show r.sourceIndex = 2892 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2848.tape R2848.word (explicit_masks _) R2848.groups
      R2848.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2848.weights by decide +kernel]
        exact R2848.endpoints_ok) (sorted_of_strict _ R2848.strict)

theorem row2849 : RowHistogram (V2K14MovingAffine22.part4[1]) := by
  let r := V2K14MovingAffine22.part4[1]
  let s := (LargeSpectra.data204.fromTape LargeSpectra.valid204 LargeSpectra.unique204 LargeSpectra.Tape204.bits LargeSpectra.Tape204.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data204.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2849.groups R2849.strict
  · rw [show r.sourceIndex = 2893 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2849.tape R2849.word (masks_on_tape LargeSpectra.data204 LargeSpectra.valid204 LargeSpectra.unique204 LargeSpectra.Tape204.bits LargeSpectra.Tape204.valid) R2849.groups
      R2849.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2849.weights by decide +kernel]
        exact R2849.endpoints_ok) (sorted_of_strict _ R2849.strict)

theorem row2850 : RowHistogram (V2K14MovingAffine22.part4[2]) := by
  let r := V2K14MovingAffine22.part4[2]
  let s := (LargeSpectra.data312.fromTape LargeSpectra.valid312 LargeSpectra.unique312 LargeSpectra.Tape312.bits LargeSpectra.Tape312.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data312.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2850.groups R2850.strict
  · rw [show r.sourceIndex = 2894 by decide +kernel]
    exact R2850.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2850.tape R2850.word (masks_on_tape LargeSpectra.data312 LargeSpectra.valid312 LargeSpectra.unique312 LargeSpectra.Tape312.bits LargeSpectra.Tape312.valid) R2850.groups
      R2850.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2850.weights by decide +kernel]
        exact R2850.endpoints_ok) (sorted_of_strict _ R2850.strict)

theorem row2851 : RowHistogram (V2K14MovingAffine22.part4[3]) := by
  let r := V2K14MovingAffine22.part4[3]
  let s := (LargeSpectra.data306.fromTape LargeSpectra.valid306 LargeSpectra.unique306 LargeSpectra.Tape306.bits LargeSpectra.Tape306.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data306.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2851.groups R2851.strict
  · rw [show r.sourceIndex = 2895 by decide +kernel]
    exact R2851.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2851.tape R2851.word (masks_on_tape LargeSpectra.data306 LargeSpectra.valid306 LargeSpectra.unique306 LargeSpectra.Tape306.bits LargeSpectra.Tape306.valid) R2851.groups
      R2851.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2851.weights by decide +kernel]
        exact R2851.endpoints_ok) (sorted_of_strict _ R2851.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
