module
public import DistinctCycleLengths.V2K14MovingAffine23
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence3016
public import DistinctCycleLengths.V2K14LargeTape167
public import DistinctCycleLengths.V2BandMarkedTape
public import DistinctCycleLengths.V2K14GroupEvidence3017
public import DistinctCycleLengths.V2K14LargeTape028
public import DistinctCycleLengths.V2K14GroupEvidence3018
public import DistinctCycleLengths.V2K14LargeTape135
public import DistinctCycleLengths.V2K14GroupEvidence3019
public import DistinctCycleLengths.V2K14LargeTape316
public import DistinctCycleLengths.V2K14GroupReport3019

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row3016 : RowHistogram (V2K14MovingAffine23.part9[0]) := by
  let r := V2K14MovingAffine23.part9[0]
  let s := (LargeSpectra.data167.fromTape LargeSpectra.valid167 LargeSpectra.unique167 LargeSpectra.Tape167.bits LargeSpectra.Tape167.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data167.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3016.groups R3016.strict
  · rw [show r.sourceIndex = 3060 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3016.tape R3016.word (masks_on_tape LargeSpectra.data167 LargeSpectra.valid167 LargeSpectra.unique167 LargeSpectra.Tape167.bits LargeSpectra.Tape167.valid) R3016.groups
      R3016.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3016.weights by decide +kernel]
        exact R3016.endpoints_ok) (sorted_of_strict _ R3016.strict)

theorem row3017 : RowHistogram (V2K14MovingAffine23.part9[1]) := by
  let r := V2K14MovingAffine23.part9[1]
  let s := (LargeSpectra.data28.fromTape LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data28.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3017.groups R3017.strict
  · rw [show r.sourceIndex = 3061 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R3017.tape R3017.word (masks_on_tape LargeSpectra.data28 LargeSpectra.valid28 LargeSpectra.unique28 LargeSpectra.Tape028.bits LargeSpectra.Tape028.valid) R3017.groups
      R3017.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3017.weights by decide +kernel]
        exact R3017.endpoints_ok) (sorted_of_strict _ R3017.strict)

theorem row3018 : RowHistogram (V2K14MovingAffine23.part9[2]) := by
  let r := V2K14MovingAffine23.part9[2]
  let s := (LargeSpectra.data135.fromTape LargeSpectra.valid135 LargeSpectra.unique135 LargeSpectra.Tape135.bits LargeSpectra.Tape135.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data135.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3018.groups R3018.strict
  · rw [show r.sourceIndex = 3062 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R3018.tape R3018.word (masks_on_tape LargeSpectra.data135 LargeSpectra.valid135 LargeSpectra.unique135 LargeSpectra.Tape135.bits LargeSpectra.Tape135.valid) R3018.groups
      R3018.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3018.weights by decide +kernel]
        exact R3018.endpoints_ok) (sorted_of_strict _ R3018.strict)

theorem row3019 : RowHistogram (V2K14MovingAffine23.part9[3]) := by
  let r := V2K14MovingAffine23.part9[3]
  let s := (LargeSpectra.data316.fromTape LargeSpectra.valid316 LargeSpectra.unique316 LargeSpectra.Tape316.bits LargeSpectra.Tape316.valid)
  apply row_histogram r s (by change (layout LargeSpectra.data316.layout.graph == layout r.graph) = true; decide +kernel) (by decide +kernel) (by decide +kernel) R3019.groups R3019.strict
  · rw [show r.sourceIndex = 3063 by decide +kernel]
    exact R3019.catalogue_report
  · exact physical_grouped r s.data.masks 2048 R3019.tape R3019.word (masks_on_tape LargeSpectra.data316 LargeSpectra.valid316 LargeSpectra.unique316 LargeSpectra.Tape316.bits LargeSpectra.Tape316.valid) R3019.groups
      R3019.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R3019.weights by decide +kernel]
        exact R3019.endpoints_ok) (sorted_of_strict _ R3019.strict)


end DistinctCycleLengths.V2K14Moving.GroupChecks
