module
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2440
public import DistinctCycleLengths.V2K14LargeTape270
public import DistinctCycleLengths.V2K14GroupEvidence2441
public import DistinctCycleLengths.V2K14LargeTape339
public import DistinctCycleLengths.V2K14GroupEvidence2442
public import DistinctCycleLengths.V2K14LargeTape084
public import DistinctCycleLengths.V2K14GroupEvidence2443
public import DistinctCycleLengths.V2K14LargeTape318
public import DistinctCycleLengths.V2K14GroupEvidence2444
public import DistinctCycleLengths.V2K14LargeTape294
public import DistinctCycleLengths.V2K14GroupEvidence2445
public import DistinctCycleLengths.V2K14LargeTape214
public import DistinctCycleLengths.V2K14GroupEvidence2446
public import DistinctCycleLengths.V2K14LargeTape181
public import DistinctCycleLengths.V2K14GroupEvidence2447

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2440 : RowHistogram (V2K14MovingAffine19.part1[0]) := by
  let r := V2K14MovingAffine19.part1[0]
  let s := (LargeSpectra.data270.complete LargeSpectra.valid270 LargeSpectra.unique270)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2440.groups R2440.strict
  · rw [show r.sourceIndex = 2484 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2440.tape R2440.word (canonical_masks LargeSpectra.data270 LargeSpectra.valid270 LargeSpectra.unique270 LargeSpectra.Tape270.bits LargeSpectra.Tape270.valid) R2440.groups
      R2440.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2440.weights by decide +kernel]
        exact R2440.endpoints_ok) (sorted_of_strict _ R2440.strict)

theorem row2441 : RowHistogram (V2K14MovingAffine19.part1[1]) := by
  let r := V2K14MovingAffine19.part1[1]
  let s := (LargeSpectra.data339.complete LargeSpectra.valid339 LargeSpectra.unique339)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2441.groups R2441.strict
  · rw [show r.sourceIndex = 2485 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2441.tape R2441.word (canonical_masks LargeSpectra.data339 LargeSpectra.valid339 LargeSpectra.unique339 LargeSpectra.Tape339.bits LargeSpectra.Tape339.valid) R2441.groups
      R2441.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2441.weights by decide +kernel]
        exact R2441.endpoints_ok) (sorted_of_strict _ R2441.strict)

theorem row2442 : RowHistogram (V2K14MovingAffine19.part1[2]) := by
  let r := V2K14MovingAffine19.part1[2]
  let s := (LargeSpectra.data84.complete LargeSpectra.valid84 LargeSpectra.unique84)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2442.groups R2442.strict
  · rw [show r.sourceIndex = 2486 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2442.tape R2442.word (canonical_masks LargeSpectra.data84 LargeSpectra.valid84 LargeSpectra.unique84 LargeSpectra.Tape084.bits LargeSpectra.Tape084.valid) R2442.groups
      R2442.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2442.weights by decide +kernel]
        exact R2442.endpoints_ok) (sorted_of_strict _ R2442.strict)

theorem row2443 : RowHistogram (V2K14MovingAffine19.part1[3]) := by
  let r := V2K14MovingAffine19.part1[3]
  let s := (LargeSpectra.data318.complete LargeSpectra.valid318 LargeSpectra.unique318)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2443.groups R2443.strict
  · rw [show r.sourceIndex = 2487 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2443.tape R2443.word (canonical_masks LargeSpectra.data318 LargeSpectra.valid318 LargeSpectra.unique318 LargeSpectra.Tape318.bits LargeSpectra.Tape318.valid) R2443.groups
      R2443.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2443.weights by decide +kernel]
        exact R2443.endpoints_ok) (sorted_of_strict _ R2443.strict)

theorem row2444 : RowHistogram (V2K14MovingAffine19.part1[4]) := by
  let r := V2K14MovingAffine19.part1[4]
  let s := (LargeSpectra.data294.complete LargeSpectra.valid294 LargeSpectra.unique294)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2444.groups R2444.strict
  · rw [show r.sourceIndex = 2488 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2444.tape R2444.word (canonical_masks LargeSpectra.data294 LargeSpectra.valid294 LargeSpectra.unique294 LargeSpectra.Tape294.bits LargeSpectra.Tape294.valid) R2444.groups
      R2444.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2444.weights by decide +kernel]
        exact R2444.endpoints_ok) (sorted_of_strict _ R2444.strict)

theorem row2445 : RowHistogram (V2K14MovingAffine19.part1[5]) := by
  let r := V2K14MovingAffine19.part1[5]
  let s := (LargeSpectra.data214.complete LargeSpectra.valid214 LargeSpectra.unique214)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2445.groups R2445.strict
  · rw [show r.sourceIndex = 2489 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2445.tape R2445.word (canonical_masks LargeSpectra.data214 LargeSpectra.valid214 LargeSpectra.unique214 LargeSpectra.Tape214.bits LargeSpectra.Tape214.valid) R2445.groups
      R2445.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2445.weights by decide +kernel]
        exact R2445.endpoints_ok) (sorted_of_strict _ R2445.strict)

theorem row2446 : RowHistogram (V2K14MovingAffine19.part1[6]) := by
  let r := V2K14MovingAffine19.part1[6]
  let s := (LargeSpectra.data181.complete LargeSpectra.valid181 LargeSpectra.unique181)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2446.groups R2446.strict
  · rw [show r.sourceIndex = 2490 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2446.tape R2446.word (canonical_masks LargeSpectra.data181 LargeSpectra.valid181 LargeSpectra.unique181 LargeSpectra.Tape181.bits LargeSpectra.Tape181.valid) R2446.groups
      R2446.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2446.weights by decide +kernel]
        exact R2446.endpoints_ok) (sorted_of_strict _ R2446.strict)

theorem row2447 : RowHistogram (V2K14MovingAffine19.part1[7]) := by
  let r := V2K14MovingAffine19.part1[7]
  let s := (LargeSpectra.data181.complete LargeSpectra.valid181 LargeSpectra.unique181)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2447.groups R2447.strict
  · rw [show r.sourceIndex = 2491 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2447.tape R2447.word (canonical_masks LargeSpectra.data181 LargeSpectra.valid181 LargeSpectra.unique181 LargeSpectra.Tape181.bits LargeSpectra.Tape181.valid) R2447.groups
      R2447.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2447.weights by decide +kernel]
        exact R2447.endpoints_ok) (sorted_of_strict _ R2447.strict)

theorem V2K14GroupRows305_covered : ∀ r ∈ V2K14MovingAffine19.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2440
  · exact row2441
  · exact row2442
  · exact row2443
  · exact row2444
  · exact row2445
  · exact row2446
  · exact row2447

end DistinctCycleLengths.V2K14Moving.GroupChecks
