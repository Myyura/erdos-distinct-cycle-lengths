module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2840
public import DistinctCycleLengths.V2K14MidShape137
public import DistinctCycleLengths.V2K14GroupEvidence2841
public import DistinctCycleLengths.V2K14LargeTape222
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2841
public import DistinctCycleLengths.V2K14GroupEvidence2842
public import DistinctCycleLengths.V2K14MidShape124
public import DistinctCycleLengths.V2K14GroupEvidence2843
public import DistinctCycleLengths.V2K14LargeTape142

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2840 : RowHistogram (V2K14MovingAffine22.part3[0]) := by
  let r := V2K14MovingAffine22.part3[0]
  let s := MidSpectra.shape137
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2840.groups R2840.strict
  · rw [show r.sourceIndex = 2884 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 161 R2840.tape R2840.word (explicit_masks _) R2840.groups
      R2840.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2840.weights by decide +kernel]
        exact R2840.endpoints_ok) (sorted_of_strict _ R2840.strict)

theorem row2841 : RowHistogram (V2K14MovingAffine22.part3[1]) := by
  let r := V2K14MovingAffine22.part3[1]
  let s := (LargeSpectra.data222.fromTape LargeSpectra.valid222 LargeSpectra.unique222 LargeSpectra.Tape222.bits LargeSpectra.Tape222.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data222.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2841.groups R2841.strict
  · rw [show r.sourceIndex = 2885 by decide +kernel]
    exact R2841.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2841.tape R2841.word (masks_on_tape LargeSpectra.data222 LargeSpectra.valid222 LargeSpectra.unique222 LargeSpectra.Tape222.bits LargeSpectra.Tape222.valid) R2841.groups
      R2841.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2841.weights by decide +kernel]
        exact R2841.endpoints_ok) (sorted_of_strict _ R2841.strict)

theorem row2842 : RowHistogram (V2K14MovingAffine22.part3[2]) := by
  let r := V2K14MovingAffine22.part3[2]
  let s := MidSpectra.shape124
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2842.groups R2842.strict
  · rw [show r.sourceIndex = 2886 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 200 R2842.tape R2842.word (explicit_masks _) R2842.groups
      R2842.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2842.weights by decide +kernel]
        exact R2842.endpoints_ok) (sorted_of_strict _ R2842.strict)

theorem row2843 : RowHistogram (V2K14MovingAffine22.part3[3]) := by
  let r := V2K14MovingAffine22.part3[3]
  let s := (LargeSpectra.data142.fromTape LargeSpectra.valid142 LargeSpectra.unique142 LargeSpectra.Tape142.bits LargeSpectra.Tape142.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data142.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2843.groups R2843.strict
  · rw [show r.sourceIndex = 2887 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2843.tape R2843.word (masks_on_tape LargeSpectra.data142 LargeSpectra.valid142 LargeSpectra.unique142 LargeSpectra.Tape142.bits LargeSpectra.Tape142.valid) R2843.groups
      R2843.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2843.weights by decide +kernel]
        exact R2843.endpoints_ok) (sorted_of_strict _ R2843.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
