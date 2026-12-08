module
public import DistinctCycleLengths.V2K14MovingAffine24
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3096
public import DistinctCycleLengths.V2K14LargeTape105
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence3097
public import DistinctCycleLengths.V2K14GroupEvidence3098
public import DistinctCycleLengths.V2K14LargeTape109
public import DistinctCycleLengths.V2K14GroupEvidence3099
public import DistinctCycleLengths.V2K14LargeTape106

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3096 : RowHistogram (V2K14MovingAffine24.part3[0]) := by
  let r := V2K14MovingAffine24.part3[0]
  let s := (LargeSpectra.data105.fromTape LargeSpectra.valid105 LargeSpectra.unique105 LargeSpectra.Tape105.bits LargeSpectra.Tape105.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data105.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3096.groups R3096.strict
  · rw [show r.sourceIndex = 3140 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3096.tape R3096.word (masks_on_tape LargeSpectra.data105 LargeSpectra.valid105 LargeSpectra.unique105 LargeSpectra.Tape105.bits LargeSpectra.Tape105.valid) R3096.groups
      R3096.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3096.weights by decide +kernel]
        exact R3096.endpoints_ok) (sorted_of_strict _ R3096.strict)

theorem row3097 : RowHistogram (V2K14MovingAffine24.part3[1]) := by
  let r := V2K14MovingAffine24.part3[1]
  let s := (LargeSpectra.data105.fromTape LargeSpectra.valid105 LargeSpectra.unique105 LargeSpectra.Tape105.bits LargeSpectra.Tape105.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data105.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3097.groups R3097.strict
  · rw [show r.sourceIndex = 3141 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3097.tape R3097.word (masks_on_tape LargeSpectra.data105 LargeSpectra.valid105 LargeSpectra.unique105 LargeSpectra.Tape105.bits LargeSpectra.Tape105.valid) R3097.groups
      R3097.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3097.weights by decide +kernel]
        exact R3097.endpoints_ok) (sorted_of_strict _ R3097.strict)

theorem row3098 : RowHistogram (V2K14MovingAffine24.part3[2]) := by
  let r := V2K14MovingAffine24.part3[2]
  let s := (LargeSpectra.data109.fromTape LargeSpectra.valid109 LargeSpectra.unique109 LargeSpectra.Tape109.bits LargeSpectra.Tape109.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data109.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3098.groups R3098.strict
  · rw [show r.sourceIndex = 3142 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3098.tape R3098.word (masks_on_tape LargeSpectra.data109 LargeSpectra.valid109 LargeSpectra.unique109 LargeSpectra.Tape109.bits LargeSpectra.Tape109.valid) R3098.groups
      R3098.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3098.weights by decide +kernel]
        exact R3098.endpoints_ok) (sorted_of_strict _ R3098.strict)

theorem row3099 : RowHistogram (V2K14MovingAffine24.part3[3]) := by
  let r := V2K14MovingAffine24.part3[3]
  let s := (LargeSpectra.data106.fromTape LargeSpectra.valid106 LargeSpectra.unique106 LargeSpectra.Tape106.bits LargeSpectra.Tape106.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data106.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3099.groups R3099.strict
  · rw [show r.sourceIndex = 3143 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3099.tape R3099.word (masks_on_tape LargeSpectra.data106 LargeSpectra.valid106 LargeSpectra.unique106 LargeSpectra.Tape106.bits LargeSpectra.Tape106.valid) R3099.groups
      R3099.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3099.weights by decide +kernel]
        exact R3099.endpoints_ok) (sorted_of_strict _ R3099.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
