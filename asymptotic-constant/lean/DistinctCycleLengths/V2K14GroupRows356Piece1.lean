module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2852
public import DistinctCycleLengths.V2K14LargeTape318
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2852
public import DistinctCycleLengths.V2K14GroupEvidence2853
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence2854
public import DistinctCycleLengths.V2K14LargeTape092
public import DistinctCycleLengths.V2K14GroupEvidence2855
public import DistinctCycleLengths.V2K14LargeTape069

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2852 : RowHistogram (V2K14MovingAffine22.part4[4]) := by
  let r := V2K14MovingAffine22.part4[4]
  let s := (LargeSpectra.data318.fromTape LargeSpectra.valid318 LargeSpectra.unique318 LargeSpectra.Tape318.bits LargeSpectra.Tape318.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data318.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2852.groups R2852.strict
  · rw [show r.sourceIndex = 2896 by decide +kernel]
    exact R2852.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2852.tape R2852.word (masks_on_tape LargeSpectra.data318 LargeSpectra.valid318 LargeSpectra.unique318 LargeSpectra.Tape318.bits LargeSpectra.Tape318.valid) R2852.groups
      R2852.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2852.weights by decide +kernel]
        exact R2852.endpoints_ok) (sorted_of_strict _ R2852.strict)

theorem row2853 : RowHistogram (V2K14MovingAffine22.part4[5]) := by
  let r := V2K14MovingAffine22.part4[5]
  let s := (LargeSpectra.data79.fromTape LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data79.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2853.groups R2853.strict
  · rw [show r.sourceIndex = 2897 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2853.tape R2853.word (masks_on_tape LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2853.groups
      R2853.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2853.weights by decide +kernel]
        exact R2853.endpoints_ok) (sorted_of_strict _ R2853.strict)

theorem row2854 : RowHistogram (V2K14MovingAffine22.part4[6]) := by
  let r := V2K14MovingAffine22.part4[6]
  let s := (LargeSpectra.data92.fromTape LargeSpectra.valid92 LargeSpectra.unique92 LargeSpectra.Tape092.bits LargeSpectra.Tape092.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data92.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2854.groups R2854.strict
  · rw [show r.sourceIndex = 2898 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2854.tape R2854.word (masks_on_tape LargeSpectra.data92 LargeSpectra.valid92 LargeSpectra.unique92 LargeSpectra.Tape092.bits LargeSpectra.Tape092.valid) R2854.groups
      R2854.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2854.weights by decide +kernel]
        exact R2854.endpoints_ok) (sorted_of_strict _ R2854.strict)

theorem row2855 : RowHistogram (V2K14MovingAffine22.part4[7]) := by
  let r := V2K14MovingAffine22.part4[7]
  let s := (LargeSpectra.data69.fromTape LargeSpectra.valid69 LargeSpectra.unique69 LargeSpectra.Tape069.bits LargeSpectra.Tape069.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data69.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2855.groups R2855.strict
  · rw [show r.sourceIndex = 2899 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2855.tape R2855.word (masks_on_tape LargeSpectra.data69 LargeSpectra.valid69 LargeSpectra.unique69 LargeSpectra.Tape069.bits LargeSpectra.Tape069.valid) R2855.groups
      R2855.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2855.weights by decide +kernel]
        exact R2855.endpoints_ok) (sorted_of_strict _ R2855.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
