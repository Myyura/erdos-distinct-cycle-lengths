module
public import DistinctCycleLengths.V2K14MovingAffine24
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3080
public import DistinctCycleLengths.V2K14Shape09
public import DistinctCycleLengths.V2K14GroupEvidence3081
public import DistinctCycleLengths.V2K14Shape08
public import DistinctCycleLengths.V2K14GroupEvidence3082
public import DistinctCycleLengths.V2K14LargeTape218
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupReport3082
public import DistinctCycleLengths.V2K14GroupEvidence3083
public import DistinctCycleLengths.V2K14GroupReport3083

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3080 : RowHistogram (V2K14MovingAffine24.part1[0]) := by
  let r := V2K14MovingAffine24.part1[0]
  let s := Spectra.shape36
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3080.groups R3080.strict
  · rw [show r.sourceIndex = 3124 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R3080.tape R3080.word (explicit_masks _) R3080.groups
      R3080.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3080.weights by decide +kernel]
        exact R3080.endpoints_ok) (sorted_of_strict _ R3080.strict)

theorem row3081 : RowHistogram (V2K14MovingAffine24.part1[1]) := by
  let r := V2K14MovingAffine24.part1[1]
  let s := Spectra.shape34
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R3081.groups R3081.strict
  · rw [show r.sourceIndex = 3125 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R3081.tape R3081.word (explicit_masks _) R3081.groups
      R3081.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3081.weights by decide +kernel]
        exact R3081.endpoints_ok) (sorted_of_strict _ R3081.strict)

theorem row3082 : RowHistogram (V2K14MovingAffine24.part1[2]) := by
  let r := V2K14MovingAffine24.part1[2]
  let s := (LargeSpectra.data218.fromTape LargeSpectra.valid218 LargeSpectra.unique218 LargeSpectra.Tape218.bits LargeSpectra.Tape218.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data218.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3082.groups R3082.strict
  · rw [show r.sourceIndex = 3126 by decide +kernel]
    exact R3082.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R3082.tape R3082.word (masks_on_tape LargeSpectra.data218 LargeSpectra.valid218 LargeSpectra.unique218 LargeSpectra.Tape218.bits LargeSpectra.Tape218.valid) R3082.groups
      R3082.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3082.weights by decide +kernel]
        exact R3082.endpoints_ok) (sorted_of_strict _ R3082.strict)

theorem row3083 : RowHistogram (V2K14MovingAffine24.part1[3]) := by
  let r := V2K14MovingAffine24.part1[3]
  let s := (LargeSpectra.data218.fromTape LargeSpectra.valid218 LargeSpectra.unique218 LargeSpectra.Tape218.bits LargeSpectra.Tape218.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data218.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3083.groups R3083.strict
  · rw [show r.sourceIndex = 3127 by decide +kernel]
    exact R3083.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R3083.tape R3083.word (masks_on_tape LargeSpectra.data218 LargeSpectra.valid218 LargeSpectra.unique218 LargeSpectra.Tape218.bits LargeSpectra.Tape218.valid) R3083.groups
      R3083.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3083.weights by decide +kernel]
        exact R3083.endpoints_ok) (sorted_of_strict _ R3083.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
