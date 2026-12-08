module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2888
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence2889
public import DistinctCycleLengths.V2K14LargeTape116
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2890
public import DistinctCycleLengths.V2K14LargeTape008
public import DistinctCycleLengths.V2K14GroupEvidence2891
public import DistinctCycleLengths.V2K14LargeTape224
public import DistinctCycleLengths.V2K14GroupReport2891

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2888 : RowHistogram (V2K14MovingAffine22.part9[0]) := by
  let r := V2K14MovingAffine22.part9[0]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2888.groups R2888.strict
  · rw [show r.sourceIndex = 2932 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2888.tape R2888.word (explicit_masks _) R2888.groups
      R2888.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2888.weights by decide +kernel]
        exact R2888.endpoints_ok) (sorted_of_strict _ R2888.strict)

theorem row2889 : RowHistogram (V2K14MovingAffine22.part9[1]) := by
  let r := V2K14MovingAffine22.part9[1]
  let s := (LargeSpectra.data116.fromTape LargeSpectra.valid116 LargeSpectra.unique116 LargeSpectra.Tape116.bits LargeSpectra.Tape116.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data116.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2889.groups R2889.strict
  · rw [show r.sourceIndex = 2933 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2889.tape R2889.word (masks_on_tape LargeSpectra.data116 LargeSpectra.valid116 LargeSpectra.unique116 LargeSpectra.Tape116.bits LargeSpectra.Tape116.valid) R2889.groups
      R2889.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2889.weights by decide +kernel]
        exact R2889.endpoints_ok) (sorted_of_strict _ R2889.strict)

theorem row2890 : RowHistogram (V2K14MovingAffine22.part9[2]) := by
  let r := V2K14MovingAffine22.part9[2]
  let s := (LargeSpectra.data8.fromTape LargeSpectra.valid8 LargeSpectra.unique8 LargeSpectra.Tape008.bits LargeSpectra.Tape008.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data8.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2890.groups R2890.strict
  · rw [show r.sourceIndex = 2934 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2890.tape R2890.word (masks_on_tape LargeSpectra.data8 LargeSpectra.valid8 LargeSpectra.unique8 LargeSpectra.Tape008.bits LargeSpectra.Tape008.valid) R2890.groups
      R2890.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2890.weights by decide +kernel]
        exact R2890.endpoints_ok) (sorted_of_strict _ R2890.strict)

theorem row2891 : RowHistogram (V2K14MovingAffine22.part9[3]) := by
  let r := V2K14MovingAffine22.part9[3]
  let s := (LargeSpectra.data224.fromTape LargeSpectra.valid224 LargeSpectra.unique224 LargeSpectra.Tape224.bits LargeSpectra.Tape224.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data224.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2891.groups R2891.strict
  · rw [show r.sourceIndex = 2935 by decide +kernel]
    exact R2891.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2891.tape R2891.word (masks_on_tape LargeSpectra.data224 LargeSpectra.valid224 LargeSpectra.unique224 LargeSpectra.Tape224.bits LargeSpectra.Tape224.valid) R2891.groups
      R2891.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2891.weights by decide +kernel]
        exact R2891.endpoints_ok) (sorted_of_strict _ R2891.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
