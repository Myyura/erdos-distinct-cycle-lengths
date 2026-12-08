module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2828
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence2829
public import DistinctCycleLengths.V2K14LargeTape253
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2829
public import DistinctCycleLengths.V2K14GroupEvidence2830
public import DistinctCycleLengths.V2K14LargeTape184
public import DistinctCycleLengths.V2K14GroupEvidence2831
public import DistinctCycleLengths.V2K14LargeTape318
public import DistinctCycleLengths.V2K14GroupReport2831

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2828 : RowHistogram (V2K14MovingAffine22.part1[4]) := by
  let r := V2K14MovingAffine22.part1[4]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2828.groups R2828.strict
  · rw [show r.sourceIndex = 2872 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2828.tape R2828.word (explicit_masks _) R2828.groups
      R2828.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2828.weights by decide +kernel]
        exact R2828.endpoints_ok) (sorted_of_strict _ R2828.strict)

theorem row2829 : RowHistogram (V2K14MovingAffine22.part1[5]) := by
  let r := V2K14MovingAffine22.part1[5]
  let s := (LargeSpectra.data253.fromTape LargeSpectra.valid253 LargeSpectra.unique253 LargeSpectra.Tape253.bits LargeSpectra.Tape253.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data253.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2829.groups R2829.strict
  · rw [show r.sourceIndex = 2873 by decide +kernel]
    exact R2829.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2829.tape R2829.word (masks_on_tape LargeSpectra.data253 LargeSpectra.valid253 LargeSpectra.unique253 LargeSpectra.Tape253.bits LargeSpectra.Tape253.valid) R2829.groups
      R2829.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2829.weights by decide +kernel]
        exact R2829.endpoints_ok) (sorted_of_strict _ R2829.strict)

theorem row2830 : RowHistogram (V2K14MovingAffine22.part1[6]) := by
  let r := V2K14MovingAffine22.part1[6]
  let s := (LargeSpectra.data184.fromTape LargeSpectra.valid184 LargeSpectra.unique184 LargeSpectra.Tape184.bits LargeSpectra.Tape184.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data184.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2830.groups R2830.strict
  · rw [show r.sourceIndex = 2874 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2830.tape R2830.word (masks_on_tape LargeSpectra.data184 LargeSpectra.valid184 LargeSpectra.unique184 LargeSpectra.Tape184.bits LargeSpectra.Tape184.valid) R2830.groups
      R2830.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2830.weights by decide +kernel]
        exact R2830.endpoints_ok) (sorted_of_strict _ R2830.strict)

theorem row2831 : RowHistogram (V2K14MovingAffine22.part1[7]) := by
  let r := V2K14MovingAffine22.part1[7]
  let s := (LargeSpectra.data318.fromTape LargeSpectra.valid318 LargeSpectra.unique318 LargeSpectra.Tape318.bits LargeSpectra.Tape318.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data318.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2831.groups R2831.strict
  · rw [show r.sourceIndex = 2875 by decide +kernel]
    exact R2831.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2831.tape R2831.word (masks_on_tape LargeSpectra.data318 LargeSpectra.valid318 LargeSpectra.unique318 LargeSpectra.Tape318.bits LargeSpectra.Tape318.valid) R2831.groups
      R2831.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2831.weights by decide +kernel]
        exact R2831.endpoints_ok) (sorted_of_strict _ R2831.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
