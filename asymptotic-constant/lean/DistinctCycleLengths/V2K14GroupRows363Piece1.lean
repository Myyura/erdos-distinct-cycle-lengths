module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2908
public import DistinctCycleLengths.V2K14LargeTape101
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2909
public import DistinctCycleLengths.V2K14MidShape110
public import DistinctCycleLengths.V2K14GroupEvidence2910
public import DistinctCycleLengths.V2K14MidShape066
public import DistinctCycleLengths.V2K14GroupEvidence2911
public import DistinctCycleLengths.V2K14LargeTape190

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2908 : RowHistogram (V2K14MovingAffine22.part11[4]) := by
  let r := V2K14MovingAffine22.part11[4]
  let s := (LargeSpectra.data101.fromTape LargeSpectra.valid101 LargeSpectra.unique101 LargeSpectra.Tape101.bits LargeSpectra.Tape101.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data101.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2908.groups R2908.strict
  · rw [show r.sourceIndex = 2952 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2908.tape R2908.word (masks_on_tape LargeSpectra.data101 LargeSpectra.valid101 LargeSpectra.unique101 LargeSpectra.Tape101.bits LargeSpectra.Tape101.valid) R2908.groups
      R2908.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2908.weights by decide +kernel]
        exact R2908.endpoints_ok) (sorted_of_strict _ R2908.strict)

theorem row2909 : RowHistogram (V2K14MovingAffine22.part11[5]) := by
  let r := V2K14MovingAffine22.part11[5]
  let s := MidSpectra.shape110
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2909.groups R2909.strict
  · rw [show r.sourceIndex = 2953 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R2909.tape R2909.word (explicit_masks _) R2909.groups
      R2909.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2909.weights by decide +kernel]
        exact R2909.endpoints_ok) (sorted_of_strict _ R2909.strict)

theorem row2910 : RowHistogram (V2K14MovingAffine22.part11[6]) := by
  let r := V2K14MovingAffine22.part11[6]
  let s := MidSpectra.shape66
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2910.groups R2910.strict
  · rw [show r.sourceIndex = 2954 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 197 R2910.tape R2910.word (explicit_masks _) R2910.groups
      R2910.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2910.weights by decide +kernel]
        exact R2910.endpoints_ok) (sorted_of_strict _ R2910.strict)

theorem row2911 : RowHistogram (V2K14MovingAffine22.part11[7]) := by
  let r := V2K14MovingAffine22.part11[7]
  let s := (LargeSpectra.data190.fromTape LargeSpectra.valid190 LargeSpectra.unique190 LargeSpectra.Tape190.bits LargeSpectra.Tape190.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data190.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2911.groups R2911.strict
  · rw [show r.sourceIndex = 2955 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2911.tape R2911.word (masks_on_tape LargeSpectra.data190 LargeSpectra.valid190 LargeSpectra.unique190 LargeSpectra.Tape190.bits LargeSpectra.Tape190.valid) R2911.groups
      R2911.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2911.weights by decide +kernel]
        exact R2911.endpoints_ok) (sorted_of_strict _ R2911.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
