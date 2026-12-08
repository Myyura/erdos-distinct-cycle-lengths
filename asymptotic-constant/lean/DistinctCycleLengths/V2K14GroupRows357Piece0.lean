module
public import DistinctCycleLengths.V2K14MovingAffine22
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2856
public import DistinctCycleLengths.V2K14LargeTape066
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence2857
public import DistinctCycleLengths.V2K14MidShape057
public import DistinctCycleLengths.V2K14GroupEvidence2858
public import DistinctCycleLengths.V2K14LargeTape325
public import DistinctCycleLengths.V2K14GroupReport2858
public import DistinctCycleLengths.V2K14GroupEvidence2859
public import DistinctCycleLengths.V2K14MidShape089

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2856 : RowHistogram (V2K14MovingAffine22.part5[0]) := by
  let r := V2K14MovingAffine22.part5[0]
  let s := (LargeSpectra.data66.fromTape LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data66.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2856.groups R2856.strict
  · rw [show r.sourceIndex = 2900 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2856.tape R2856.word (masks_on_tape LargeSpectra.data66 LargeSpectra.valid66 LargeSpectra.unique66 LargeSpectra.Tape066.bits LargeSpectra.Tape066.valid) R2856.groups
      R2856.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2856.weights by decide +kernel]
        exact R2856.endpoints_ok) (sorted_of_strict _ R2856.strict)

theorem row2857 : RowHistogram (V2K14MovingAffine22.part5[1]) := by
  let r := V2K14MovingAffine22.part5[1]
  let s := MidSpectra.shape57
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2857.groups R2857.strict
  · rw [show r.sourceIndex = 2901 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2857.tape R2857.word (explicit_masks _) R2857.groups
      R2857.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2857.weights by decide +kernel]
        exact R2857.endpoints_ok) (sorted_of_strict _ R2857.strict)

theorem row2858 : RowHistogram (V2K14MovingAffine22.part5[2]) := by
  let r := V2K14MovingAffine22.part5[2]
  let s := (LargeSpectra.data325.fromTape LargeSpectra.valid325 LargeSpectra.unique325 LargeSpectra.Tape325.bits LargeSpectra.Tape325.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data325.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R2858.groups R2858.strict
  · rw [show r.sourceIndex = 2902 by decide +kernel]
    exact R2858.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R2858.tape R2858.word (masks_on_tape LargeSpectra.data325 LargeSpectra.valid325 LargeSpectra.unique325 LargeSpectra.Tape325.bits LargeSpectra.Tape325.valid) R2858.groups
      R2858.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2858.weights by decide +kernel]
        exact R2858.endpoints_ok) (sorted_of_strict _ R2858.strict)

theorem row2859 : RowHistogram (V2K14MovingAffine22.part5[3]) := by
  let r := V2K14MovingAffine22.part5[3]
  let s := MidSpectra.shape89
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2859.groups R2859.strict
  · rw [show r.sourceIndex = 2903 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 199 R2859.tape R2859.word (explicit_masks _) R2859.groups
      R2859.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2859.weights by decide +kernel]
        exact R2859.endpoints_ok) (sorted_of_strict _ R2859.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
