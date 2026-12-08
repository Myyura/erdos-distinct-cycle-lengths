module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2868
public import DistinctCycleLengths.V2K14LargeTape328
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2868
public import DistinctCycleLengths.V2K14GroupEvidence2869
public import DistinctCycleLengths.V2K14MidShape107
public import DistinctCycleLengths.V2K14GroupEvidence2870
public import DistinctCycleLengths.V2K14LargeTape223
public import DistinctCycleLengths.V2K14GroupReport2870
public import DistinctCycleLengths.V2K14GroupEvidence2871
public import DistinctCycleLengths.V2K14LargeTape271
public import DistinctCycleLengths.V2K14GroupReport2871

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2868 : RowHistogram (V2K14MovingAffine22.part6[4]) := by
  let r := V2K14MovingAffine22.part6[4]
  let s := (LargeSpectra.data328.fromTape LargeSpectra.valid328 LargeSpectra.unique328 LargeSpectra.Tape328.bits LargeSpectra.Tape328.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data328.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2868.groups R2868.strict
  · rw [show r.sourceIndex = 2912 by decide +kernel]
    exact R2868.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2868.tape R2868.word (masks_on_tape LargeSpectra.data328 LargeSpectra.valid328 LargeSpectra.unique328 LargeSpectra.Tape328.bits LargeSpectra.Tape328.valid) R2868.groups
      R2868.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2868.weights by decide +kernel]
        exact R2868.endpoints_ok) (sorted_of_strict _ R2868.strict)

theorem row2869 : RowHistogram (V2K14MovingAffine22.part6[5]) := by
  let r := V2K14MovingAffine22.part6[5]
  let s := MidSpectra.shape107
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2869.groups R2869.strict
  · rw [show r.sourceIndex = 2913 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2869.tape R2869.word (explicit_masks _) R2869.groups
      R2869.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2869.weights by decide +kernel]
        exact R2869.endpoints_ok) (sorted_of_strict _ R2869.strict)

theorem row2870 : RowHistogram (V2K14MovingAffine22.part6[6]) := by
  let r := V2K14MovingAffine22.part6[6]
  let s := (LargeSpectra.data223.fromTape LargeSpectra.valid223 LargeSpectra.unique223 LargeSpectra.Tape223.bits LargeSpectra.Tape223.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data223.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2870.groups R2870.strict
  · rw [show r.sourceIndex = 2914 by decide +kernel]
    exact R2870.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2870.tape R2870.word (masks_on_tape LargeSpectra.data223 LargeSpectra.valid223 LargeSpectra.unique223 LargeSpectra.Tape223.bits LargeSpectra.Tape223.valid) R2870.groups
      R2870.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2870.weights by decide +kernel]
        exact R2870.endpoints_ok) (sorted_of_strict _ R2870.strict)

theorem row2871 : RowHistogram (V2K14MovingAffine22.part6[7]) := by
  let r := V2K14MovingAffine22.part6[7]
  let s := (LargeSpectra.data271.fromTape LargeSpectra.valid271 LargeSpectra.unique271 LargeSpectra.Tape271.bits LargeSpectra.Tape271.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data271.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2871.groups R2871.strict
  · rw [show r.sourceIndex = 2915 by decide +kernel]
    exact R2871.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2871.tape R2871.word (masks_on_tape LargeSpectra.data271 LargeSpectra.valid271 LargeSpectra.unique271 LargeSpectra.Tape271.bits LargeSpectra.Tape271.valid) R2871.groups
      R2871.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2871.weights by decide +kernel]
        exact R2871.endpoints_ok) (sorted_of_strict _ R2871.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
