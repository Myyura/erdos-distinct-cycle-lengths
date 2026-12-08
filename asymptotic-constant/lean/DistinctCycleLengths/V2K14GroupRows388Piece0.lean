module
public import DistinctCycleLengths.V2K14MovingAffine24
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3104
public import DistinctCycleLengths.V2K14Shape27
public import DistinctCycleLengths.V2K14GroupEvidence3105
public import DistinctCycleLengths.V2K14LargeTape000
public import DistinctCycleLengths.V2BandMarkedTape

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3104 : RowHistogram (V2K14MovingAffine24.part4[0]) := by
  let r := V2K14MovingAffine24.part4[0]
  let s := Spectra.shape109
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3104.groups R3104.strict
  · rw [show r.sourceIndex = 3148 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 41 R3104.tape R3104.word (explicit_masks _) R3104.groups
      R3104.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3104.weights by decide +kernel]
        exact R3104.endpoints_ok) (sorted_of_strict _ R3104.strict)

theorem row3105 : RowHistogram (V2K14MovingAffine24.part4[1]) := by
  let r := V2K14MovingAffine24.part4[1]
  let s := (LargeSpectra.data0.fromTape LargeSpectra.valid0 LargeSpectra.unique0 LargeSpectra.Tape000.bits LargeSpectra.Tape000.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data0.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3105.groups R3105.strict
  · rw [show r.sourceIndex = 3149 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R3105.tape R3105.word (masks_on_tape LargeSpectra.data0 LargeSpectra.valid0 LargeSpectra.unique0 LargeSpectra.Tape000.bits LargeSpectra.Tape000.valid) R3105.groups
      R3105.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3105.weights by decide +kernel]
        exact R3105.endpoints_ok) (sorted_of_strict _ R3105.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
