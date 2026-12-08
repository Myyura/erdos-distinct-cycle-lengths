module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2844
public import DistinctCycleLengths.V2K14LargeTape184
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2845
public import DistinctCycleLengths.V2K14LargeTape213
public import DistinctCycleLengths.V2K14GroupEvidence2846
public import DistinctCycleLengths.V2K14MidShape135
public import DistinctCycleLengths.V2K14GroupEvidence2847
public import DistinctCycleLengths.V2K14LargeTape084

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2844 : RowHistogram (V2K14MovingAffine22.part3[4]) := by
  let r := V2K14MovingAffine22.part3[4]
  let s := (LargeSpectra.data184.fromTape LargeSpectra.valid184 LargeSpectra.unique184 LargeSpectra.Tape184.bits LargeSpectra.Tape184.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data184.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2844.groups R2844.strict
  · rw [show r.sourceIndex = 2888 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2844.tape R2844.word (masks_on_tape LargeSpectra.data184 LargeSpectra.valid184 LargeSpectra.unique184 LargeSpectra.Tape184.bits LargeSpectra.Tape184.valid) R2844.groups
      R2844.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2844.weights by decide +kernel]
        exact R2844.endpoints_ok) (sorted_of_strict _ R2844.strict)

theorem row2845 : RowHistogram (V2K14MovingAffine22.part3[5]) := by
  let r := V2K14MovingAffine22.part3[5]
  let s := (LargeSpectra.data213.fromTape LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data213.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2845.groups R2845.strict
  · rw [show r.sourceIndex = 2889 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2845.tape R2845.word (masks_on_tape LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R2845.groups
      R2845.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2845.weights by decide +kernel]
        exact R2845.endpoints_ok) (sorted_of_strict _ R2845.strict)

theorem row2846 : RowHistogram (V2K14MovingAffine22.part3[6]) := by
  let r := V2K14MovingAffine22.part3[6]
  let s := MidSpectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2846.groups R2846.strict
  · rw [show r.sourceIndex = 2890 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 186 R2846.tape R2846.word (explicit_masks _) R2846.groups
      R2846.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2846.weights by decide +kernel]
        exact R2846.endpoints_ok) (sorted_of_strict _ R2846.strict)

theorem row2847 : RowHistogram (V2K14MovingAffine22.part3[7]) := by
  let r := V2K14MovingAffine22.part3[7]
  let s := (LargeSpectra.data84.fromTape LargeSpectra.valid84 LargeSpectra.unique84 LargeSpectra.Tape084.bits LargeSpectra.Tape084.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data84.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2847.groups R2847.strict
  · rw [show r.sourceIndex = 2891 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2847.tape R2847.word (masks_on_tape LargeSpectra.data84 LargeSpectra.valid84 LargeSpectra.unique84 LargeSpectra.Tape084.bits LargeSpectra.Tape084.valid) R2847.groups
      R2847.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2847.weights by decide +kernel]
        exact R2847.endpoints_ok) (sorted_of_strict _ R2847.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
