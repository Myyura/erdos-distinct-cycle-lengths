module
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2368
public import DistinctCycleLengths.V2K14MidShape060
public import DistinctCycleLengths.V2K14GroupEvidence2369
public import DistinctCycleLengths.V2K14LargeTape275
public import DistinctCycleLengths.V2K14GroupEvidence2370
public import DistinctCycleLengths.V2K14MidShape128
public import DistinctCycleLengths.V2K14GroupEvidence2371
public import DistinctCycleLengths.V2K14LargeTape318
public import DistinctCycleLengths.V2K14GroupEvidence2372
public import DistinctCycleLengths.V2K14LargeTape161
public import DistinctCycleLengths.V2K14GroupEvidence2373
public import DistinctCycleLengths.V2K14LargeTape152
public import DistinctCycleLengths.V2K14GroupEvidence2374
public import DistinctCycleLengths.V2K14LargeTape138
public import DistinctCycleLengths.V2K14GroupEvidence2375
public import DistinctCycleLengths.V2K14LargeTape140

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2368 : RowHistogram (V2K14MovingAffine18.part8[0]) := by
  let r := V2K14MovingAffine18.part8[0]
  let s := MidSpectra.shape60
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2368.groups R2368.strict
  · rw [show r.sourceIndex = 2412 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2368.tape R2368.word (explicit_masks _) R2368.groups
      R2368.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2368.weights by decide +kernel]
        exact R2368.endpoints_ok) (sorted_of_strict _ R2368.strict)

theorem row2369 : RowHistogram (V2K14MovingAffine18.part8[1]) := by
  let r := V2K14MovingAffine18.part8[1]
  let s := (LargeSpectra.data275.complete LargeSpectra.valid275 LargeSpectra.unique275)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2369.groups R2369.strict
  · rw [show r.sourceIndex = 2413 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2369.tape R2369.word (canonical_masks LargeSpectra.data275 LargeSpectra.valid275 LargeSpectra.unique275 LargeSpectra.Tape275.bits LargeSpectra.Tape275.valid) R2369.groups
      R2369.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2369.weights by decide +kernel]
        exact R2369.endpoints_ok) (sorted_of_strict _ R2369.strict)

theorem row2370 : RowHistogram (V2K14MovingAffine18.part8[2]) := by
  let r := V2K14MovingAffine18.part8[2]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2370.groups R2370.strict
  · rw [show r.sourceIndex = 2414 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2370.tape R2370.word (explicit_masks _) R2370.groups
      R2370.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2370.weights by decide +kernel]
        exact R2370.endpoints_ok) (sorted_of_strict _ R2370.strict)

theorem row2371 : RowHistogram (V2K14MovingAffine18.part8[3]) := by
  let r := V2K14MovingAffine18.part8[3]
  let s := (LargeSpectra.data318.complete LargeSpectra.valid318 LargeSpectra.unique318)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2371.groups R2371.strict
  · rw [show r.sourceIndex = 2415 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2371.tape R2371.word (canonical_masks LargeSpectra.data318 LargeSpectra.valid318 LargeSpectra.unique318 LargeSpectra.Tape318.bits LargeSpectra.Tape318.valid) R2371.groups
      R2371.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2371.weights by decide +kernel]
        exact R2371.endpoints_ok) (sorted_of_strict _ R2371.strict)

theorem row2372 : RowHistogram (V2K14MovingAffine18.part8[4]) := by
  let r := V2K14MovingAffine18.part8[4]
  let s := (LargeSpectra.data161.complete LargeSpectra.valid161 LargeSpectra.unique161)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2372.groups R2372.strict
  · rw [show r.sourceIndex = 2416 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2372.tape R2372.word (canonical_masks LargeSpectra.data161 LargeSpectra.valid161 LargeSpectra.unique161 LargeSpectra.Tape161.bits LargeSpectra.Tape161.valid) R2372.groups
      R2372.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2372.weights by decide +kernel]
        exact R2372.endpoints_ok) (sorted_of_strict _ R2372.strict)

theorem row2373 : RowHistogram (V2K14MovingAffine18.part8[5]) := by
  let r := V2K14MovingAffine18.part8[5]
  let s := (LargeSpectra.data152.complete LargeSpectra.valid152 LargeSpectra.unique152)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2373.groups R2373.strict
  · rw [show r.sourceIndex = 2417 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2373.tape R2373.word (canonical_masks LargeSpectra.data152 LargeSpectra.valid152 LargeSpectra.unique152 LargeSpectra.Tape152.bits LargeSpectra.Tape152.valid) R2373.groups
      R2373.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2373.weights by decide +kernel]
        exact R2373.endpoints_ok) (sorted_of_strict _ R2373.strict)

theorem row2374 : RowHistogram (V2K14MovingAffine18.part8[6]) := by
  let r := V2K14MovingAffine18.part8[6]
  let s := (LargeSpectra.data138.complete LargeSpectra.valid138 LargeSpectra.unique138)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2374.groups R2374.strict
  · rw [show r.sourceIndex = 2418 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2374.tape R2374.word (canonical_masks LargeSpectra.data138 LargeSpectra.valid138 LargeSpectra.unique138 LargeSpectra.Tape138.bits LargeSpectra.Tape138.valid) R2374.groups
      R2374.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2374.weights by decide +kernel]
        exact R2374.endpoints_ok) (sorted_of_strict _ R2374.strict)

theorem row2375 : RowHistogram (V2K14MovingAffine18.part8[7]) := by
  let r := V2K14MovingAffine18.part8[7]
  let s := (LargeSpectra.data140.complete LargeSpectra.valid140 LargeSpectra.unique140)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2375.groups R2375.strict
  · rw [show r.sourceIndex = 2419 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2375.tape R2375.word (canonical_masks LargeSpectra.data140 LargeSpectra.valid140 LargeSpectra.unique140 LargeSpectra.Tape140.bits LargeSpectra.Tape140.valid) R2375.groups
      R2375.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2375.weights by decide +kernel]
        exact R2375.endpoints_ok) (sorted_of_strict _ R2375.strict)

theorem V2K14GroupRows296_covered : ∀ r ∈ V2K14MovingAffine18.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2368
  · exact row2369
  · exact row2370
  · exact row2371
  · exact row2372
  · exact row2373
  · exact row2374
  · exact row2375

end DistinctCycleLengths.V2K14Moving.GroupChecks
