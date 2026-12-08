module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2880
public import DistinctCycleLengths.V2K14MidShape041
public import DistinctCycleLengths.V2K14GroupEvidence2881
public import DistinctCycleLengths.V2K14MidShape105
public import DistinctCycleLengths.V2K14GroupEvidence2882
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2883
public import DistinctCycleLengths.V2K14MidShape087

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2880 : RowHistogram (V2K14MovingAffine22.part8[0]) := by
  let r := V2K14MovingAffine22.part8[0]
  let s := MidSpectra.shape41
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2880.groups R2880.strict
  · rw [show r.sourceIndex = 2924 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2880.tape R2880.word (explicit_masks _) R2880.groups
      R2880.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2880.weights by decide +kernel]
        exact R2880.endpoints_ok) (sorted_of_strict _ R2880.strict)

theorem row2881 : RowHistogram (V2K14MovingAffine22.part8[1]) := by
  let r := V2K14MovingAffine22.part8[1]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2881.groups R2881.strict
  · rw [show r.sourceIndex = 2925 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2881.tape R2881.word (explicit_masks _) R2881.groups
      R2881.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2881.weights by decide +kernel]
        exact R2881.endpoints_ok) (sorted_of_strict _ R2881.strict)

theorem row2882 : RowHistogram (V2K14MovingAffine22.part8[2]) := by
  let r := V2K14MovingAffine22.part8[2]
  let s := (LargeSpectra.data79.fromTape LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data79.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2882.groups R2882.strict
  · rw [show r.sourceIndex = 2926 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2882.tape R2882.word (masks_on_tape LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2882.groups
      R2882.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2882.weights by decide +kernel]
        exact R2882.endpoints_ok) (sorted_of_strict _ R2882.strict)

theorem row2883 : RowHistogram (V2K14MovingAffine22.part8[3]) := by
  let r := V2K14MovingAffine22.part8[3]
  let s := MidSpectra.shape87
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2883.groups R2883.strict
  · rw [show r.sourceIndex = 2927 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2883.tape R2883.word (explicit_masks _) R2883.groups
      R2883.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2883.weights by decide +kernel]
        exact R2883.endpoints_ok) (sorted_of_strict _ R2883.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
