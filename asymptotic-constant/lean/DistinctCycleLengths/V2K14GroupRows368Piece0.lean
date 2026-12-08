module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2944
public import DistinctCycleLengths.V2K14MidShape128
public import DistinctCycleLengths.V2K14GroupEvidence2945
public import DistinctCycleLengths.V2K14MidShape004
public import DistinctCycleLengths.V2K14GroupEvidence2946
public import DistinctCycleLengths.V2K14LargeTape318
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport2946
public import DistinctCycleLengths.V2K14GroupEvidence2947
public import DistinctCycleLengths.V2K14MidShape085

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2944 : RowHistogram (V2K14MovingAffine23.part0[0]) := by
  let r := V2K14MovingAffine23.part0[0]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2944.groups R2944.strict
  · rw [show r.sourceIndex = 2988 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2944.tape R2944.word (explicit_masks _) R2944.groups
      R2944.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2944.weights by decide +kernel]
        exact R2944.endpoints_ok) (sorted_of_strict _ R2944.strict)

theorem row2945 : RowHistogram (V2K14MovingAffine23.part0[1]) := by
  let r := V2K14MovingAffine23.part0[1]
  let s := MidSpectra.shape4
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2945.groups R2945.strict
  · rw [show r.sourceIndex = 2989 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2945.tape R2945.word (explicit_masks _) R2945.groups
      R2945.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2945.weights by decide +kernel]
        exact R2945.endpoints_ok) (sorted_of_strict _ R2945.strict)

theorem row2946 : RowHistogram (V2K14MovingAffine23.part0[2]) := by
  let r := V2K14MovingAffine23.part0[2]
  let s := (LargeSpectra.data318.fromTape LargeSpectra.valid318 LargeSpectra.unique318 LargeSpectra.Tape318.bits LargeSpectra.Tape318.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data318.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2946.groups R2946.strict
  · rw [show r.sourceIndex = 2990 by decide +kernel]
    exact R2946.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2946.tape R2946.word (masks_on_tape LargeSpectra.data318 LargeSpectra.valid318 LargeSpectra.unique318 LargeSpectra.Tape318.bits LargeSpectra.Tape318.valid) R2946.groups
      R2946.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2946.weights by decide +kernel]
        exact R2946.endpoints_ok) (sorted_of_strict _ R2946.strict)

theorem row2947 : RowHistogram (V2K14MovingAffine23.part0[3]) := by
  let r := V2K14MovingAffine23.part0[3]
  let s := MidSpectra.shape85
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2947.groups R2947.strict
  · rw [show r.sourceIndex = 2991 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 209 R2947.tape R2947.word (explicit_masks _) R2947.groups
      R2947.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2947.weights by decide +kernel]
        exact R2947.endpoints_ok) (sorted_of_strict _ R2947.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
