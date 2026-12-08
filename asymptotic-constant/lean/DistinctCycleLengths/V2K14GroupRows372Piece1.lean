module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2980
public import DistinctCycleLengths.V2K14MidShape079
public import DistinctCycleLengths.V2K14GroupEvidence2981
public import DistinctCycleLengths.V2K14LargeTape120
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2982
public import DistinctCycleLengths.V2K14LargeTape256
public import DistinctCycleLengths.V2K14GroupReport2982
public import DistinctCycleLengths.V2K14GroupEvidence2983
public import DistinctCycleLengths.V2K14MidShape061

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2980 : RowHistogram (V2K14MovingAffine23.part4[4]) := by
  let r := V2K14MovingAffine23.part4[4]
  let s := MidSpectra.shape79
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2980.groups R2980.strict
  · rw [show r.sourceIndex = 3024 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2980.tape R2980.word (explicit_masks _) R2980.groups
      R2980.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2980.weights by decide +kernel]
        exact R2980.endpoints_ok) (sorted_of_strict _ R2980.strict)

theorem row2981 : RowHistogram (V2K14MovingAffine23.part4[5]) := by
  let r := V2K14MovingAffine23.part4[5]
  let s := (LargeSpectra.data120.fromTape LargeSpectra.valid120 LargeSpectra.unique120 LargeSpectra.Tape120.bits LargeSpectra.Tape120.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data120.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2981.groups R2981.strict
  · rw [show r.sourceIndex = 3025 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2981.tape R2981.word (masks_on_tape LargeSpectra.data120 LargeSpectra.valid120 LargeSpectra.unique120 LargeSpectra.Tape120.bits LargeSpectra.Tape120.valid) R2981.groups
      R2981.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2981.weights by decide +kernel]
        exact R2981.endpoints_ok) (sorted_of_strict _ R2981.strict)

theorem row2982 : RowHistogram (V2K14MovingAffine23.part4[6]) := by
  let r := V2K14MovingAffine23.part4[6]
  let s := (LargeSpectra.data256.fromTape LargeSpectra.valid256 LargeSpectra.unique256 LargeSpectra.Tape256.bits LargeSpectra.Tape256.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data256.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2982.groups R2982.strict
  · rw [show r.sourceIndex = 3026 by decide +kernel]
    exact R2982.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2982.tape R2982.word (masks_on_tape LargeSpectra.data256 LargeSpectra.valid256 LargeSpectra.unique256 LargeSpectra.Tape256.bits LargeSpectra.Tape256.valid) R2982.groups
      R2982.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2982.weights by decide +kernel]
        exact R2982.endpoints_ok) (sorted_of_strict _ R2982.strict)

theorem row2983 : RowHistogram (V2K14MovingAffine23.part4[7]) := by
  let r := V2K14MovingAffine23.part4[7]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2983.groups R2983.strict
  · rw [show r.sourceIndex = 3027 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2983.tape R2983.word (explicit_masks _) R2983.groups
      R2983.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2983.weights by decide +kernel]
        exact R2983.endpoints_ok) (sorted_of_strict _ R2983.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
