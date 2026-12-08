module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2872
public import DistinctCycleLengths.V2K14MidShape024
public import DistinctCycleLengths.V2K14GroupEvidence2873
public import DistinctCycleLengths.V2K14MidShape120
public import DistinctCycleLengths.V2K14GroupEvidence2874
public import DistinctCycleLengths.V2K14LargeTape277
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2874
public import DistinctCycleLengths.V2K14GroupEvidence2875
public import DistinctCycleLengths.V2K14LargeTape052

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2872 : RowHistogram (V2K14MovingAffine22.part7[0]) := by
  let r := V2K14MovingAffine22.part7[0]
  let s := MidSpectra.shape24
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2872.groups R2872.strict
  · rw [show r.sourceIndex = 2916 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 95 R2872.tape R2872.word (explicit_masks _) R2872.groups
      R2872.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2872.weights by decide +kernel]
        exact R2872.endpoints_ok) (sorted_of_strict _ R2872.strict)

theorem row2873 : RowHistogram (V2K14MovingAffine22.part7[1]) := by
  let r := V2K14MovingAffine22.part7[1]
  let s := MidSpectra.shape120
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2873.groups R2873.strict
  · rw [show r.sourceIndex = 2917 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 174 R2873.tape R2873.word (explicit_masks _) R2873.groups
      R2873.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2873.weights by decide +kernel]
        exact R2873.endpoints_ok) (sorted_of_strict _ R2873.strict)

theorem row2874 : RowHistogram (V2K14MovingAffine22.part7[2]) := by
  let r := V2K14MovingAffine22.part7[2]
  let s := (LargeSpectra.data277.fromTape LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data277.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2874.groups R2874.strict
  · rw [show r.sourceIndex = 2918 by decide +kernel]
    exact R2874.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2874.tape R2874.word (masks_on_tape LargeSpectra.data277 LargeSpectra.valid277 LargeSpectra.unique277 LargeSpectra.Tape277.bits LargeSpectra.Tape277.valid) R2874.groups
      R2874.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2874.weights by decide +kernel]
        exact R2874.endpoints_ok) (sorted_of_strict _ R2874.strict)

theorem row2875 : RowHistogram (V2K14MovingAffine22.part7[3]) := by
  let r := V2K14MovingAffine22.part7[3]
  let s := (LargeSpectra.data52.fromTape LargeSpectra.valid52 LargeSpectra.unique52 LargeSpectra.Tape052.bits LargeSpectra.Tape052.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data52.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2875.groups R2875.strict
  · rw [show r.sourceIndex = 2919 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2875.tape R2875.word (masks_on_tape LargeSpectra.data52 LargeSpectra.valid52 LargeSpectra.unique52 LargeSpectra.Tape052.bits LargeSpectra.Tape052.valid) R2875.groups
      R2875.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2875.weights by decide +kernel]
        exact R2875.endpoints_ok) (sorted_of_strict _ R2875.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
