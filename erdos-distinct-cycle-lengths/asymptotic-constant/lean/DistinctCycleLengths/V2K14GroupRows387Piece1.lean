module
public import DistinctCycleLengths.V2K14MovingAffine24
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3100
public import DistinctCycleLengths.V2K14LargeTape216
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport3100
public import DistinctCycleLengths.V2K14GroupEvidence3101
public import DistinctCycleLengths.V2K14LargeTape102
public import DistinctCycleLengths.V2K14GroupEvidence3102
public import DistinctCycleLengths.V2K14LargeTape001
public import DistinctCycleLengths.V2K14GroupEvidence3103
public import DistinctCycleLengths.V2K14LargeTape002

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3100 : RowHistogram (V2K14MovingAffine24.part3[4]) := by
  let r := V2K14MovingAffine24.part3[4]
  let s := (LargeSpectra.data216.fromTape LargeSpectra.valid216 LargeSpectra.unique216 LargeSpectra.Tape216.bits LargeSpectra.Tape216.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data216.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3100.groups R3100.strict
  · rw [show r.sourceIndex = 3144 by decide +kernel]
    exact R3100.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R3100.tape R3100.word (masks_on_tape LargeSpectra.data216 LargeSpectra.valid216 LargeSpectra.unique216 LargeSpectra.Tape216.bits LargeSpectra.Tape216.valid) R3100.groups
      R3100.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3100.weights by decide +kernel]
        exact R3100.endpoints_ok) (sorted_of_strict _ R3100.strict)

theorem row3101 : RowHistogram (V2K14MovingAffine24.part3[5]) := by
  let r := V2K14MovingAffine24.part3[5]
  let s := (LargeSpectra.data102.fromTape LargeSpectra.valid102 LargeSpectra.unique102 LargeSpectra.Tape102.bits LargeSpectra.Tape102.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data102.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3101.groups R3101.strict
  · rw [show r.sourceIndex = 3145 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3101.tape R3101.word (masks_on_tape LargeSpectra.data102 LargeSpectra.valid102 LargeSpectra.unique102 LargeSpectra.Tape102.bits LargeSpectra.Tape102.valid) R3101.groups
      R3101.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3101.weights by decide +kernel]
        exact R3101.endpoints_ok) (sorted_of_strict _ R3101.strict)

theorem row3102 : RowHistogram (V2K14MovingAffine24.part3[6]) := by
  let r := V2K14MovingAffine24.part3[6]
  let s := (LargeSpectra.data1.fromTape LargeSpectra.valid1 LargeSpectra.unique1 LargeSpectra.Tape001.bits LargeSpectra.Tape001.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data1.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3102.groups R3102.strict
  · rw [show r.sourceIndex = 3146 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R3102.tape R3102.word (masks_on_tape LargeSpectra.data1 LargeSpectra.valid1 LargeSpectra.unique1 LargeSpectra.Tape001.bits LargeSpectra.Tape001.valid) R3102.groups
      R3102.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3102.weights by decide +kernel]
        exact R3102.endpoints_ok) (sorted_of_strict _ R3102.strict)

theorem row3103 : RowHistogram (V2K14MovingAffine24.part3[7]) := by
  let r := V2K14MovingAffine24.part3[7]
  let s := (LargeSpectra.data2.fromTape LargeSpectra.valid2 LargeSpectra.unique2 LargeSpectra.Tape002.bits LargeSpectra.Tape002.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data2.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3103.groups R3103.strict
  · rw [show r.sourceIndex = 3147 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R3103.tape R3103.word (masks_on_tape LargeSpectra.data2 LargeSpectra.valid2 LargeSpectra.unique2 LargeSpectra.Tape002.bits LargeSpectra.Tape002.valid) R3103.groups
      R3103.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3103.weights by decide +kernel]
        exact R3103.endpoints_ok) (sorted_of_strict _ R3103.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
