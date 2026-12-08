module
public import DistinctCycleLengths.V2K14MovingAffine18
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2320
public import DistinctCycleLengths.V2K14MidShape055
public import DistinctCycleLengths.V2K14GroupEvidence2321
public import DistinctCycleLengths.V2K14LargeTape049
public import DistinctCycleLengths.V2K14GroupEvidence2322
public import DistinctCycleLengths.V2K14LargeTape038
public import DistinctCycleLengths.V2K14GroupEvidence2323
public import DistinctCycleLengths.V2K14MidShape128
public import DistinctCycleLengths.V2K14GroupEvidence2324
public import DistinctCycleLengths.V2K14LargeTape262
public import DistinctCycleLengths.V2K14GroupEvidence2325
public import DistinctCycleLengths.V2K14LargeTape036
public import DistinctCycleLengths.V2K14GroupEvidence2326
public import DistinctCycleLengths.V2K14LargeTape007
public import DistinctCycleLengths.V2K14GroupEvidence2327
public import DistinctCycleLengths.V2K14LargeTape326

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2320 : RowHistogram (V2K14MovingAffine18.part2[0]) := by
  let r := V2K14MovingAffine18.part2[0]
  let s := MidSpectra.shape55
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2320.groups R2320.strict
  · rw [show r.sourceIndex = 2364 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2320.tape R2320.word (explicit_masks _) R2320.groups
      R2320.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2320.weights by decide +kernel]
        exact R2320.endpoints_ok) (sorted_of_strict _ R2320.strict)

theorem row2321 : RowHistogram (V2K14MovingAffine18.part2[1]) := by
  let r := V2K14MovingAffine18.part2[1]
  let s := (LargeSpectra.data49.complete LargeSpectra.valid49 LargeSpectra.unique49)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2321.groups R2321.strict
  · rw [show r.sourceIndex = 2365 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2321.tape R2321.word (canonical_masks LargeSpectra.data49 LargeSpectra.valid49 LargeSpectra.unique49 LargeSpectra.Tape049.bits LargeSpectra.Tape049.valid) R2321.groups
      R2321.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2321.weights by decide +kernel]
        exact R2321.endpoints_ok) (sorted_of_strict _ R2321.strict)

theorem row2322 : RowHistogram (V2K14MovingAffine18.part2[2]) := by
  let r := V2K14MovingAffine18.part2[2]
  let s := (LargeSpectra.data38.complete LargeSpectra.valid38 LargeSpectra.unique38)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2322.groups R2322.strict
  · rw [show r.sourceIndex = 2366 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2322.tape R2322.word (canonical_masks LargeSpectra.data38 LargeSpectra.valid38 LargeSpectra.unique38 LargeSpectra.Tape038.bits LargeSpectra.Tape038.valid) R2322.groups
      R2322.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2322.weights by decide +kernel]
        exact R2322.endpoints_ok) (sorted_of_strict _ R2322.strict)

theorem row2323 : RowHistogram (V2K14MovingAffine18.part2[3]) := by
  let r := V2K14MovingAffine18.part2[3]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2323.groups R2323.strict
  · rw [show r.sourceIndex = 2367 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2323.tape R2323.word (explicit_masks _) R2323.groups
      R2323.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R2323.weights by decide +kernel]
        exact R2323.endpoints_ok) (sorted_of_strict _ R2323.strict)

theorem row2324 : RowHistogram (V2K14MovingAffine18.part2[4]) := by
  let r := V2K14MovingAffine18.part2[4]
  let s := (LargeSpectra.data262.complete LargeSpectra.valid262 LargeSpectra.unique262)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2324.groups R2324.strict
  · rw [show r.sourceIndex = 2368 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2324.tape R2324.word (canonical_masks LargeSpectra.data262 LargeSpectra.valid262 LargeSpectra.unique262 LargeSpectra.Tape262.bits LargeSpectra.Tape262.valid) R2324.groups
      R2324.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2324.weights by decide +kernel]
        exact R2324.endpoints_ok) (sorted_of_strict _ R2324.strict)

theorem row2325 : RowHistogram (V2K14MovingAffine18.part2[5]) := by
  let r := V2K14MovingAffine18.part2[5]
  let s := (LargeSpectra.data36.complete LargeSpectra.valid36 LargeSpectra.unique36)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2325.groups R2325.strict
  · rw [show r.sourceIndex = 2369 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2325.tape R2325.word (canonical_masks LargeSpectra.data36 LargeSpectra.valid36 LargeSpectra.unique36 LargeSpectra.Tape036.bits LargeSpectra.Tape036.valid) R2325.groups
      R2325.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2325.weights by decide +kernel]
        exact R2325.endpoints_ok) (sorted_of_strict _ R2325.strict)

theorem row2326 : RowHistogram (V2K14MovingAffine18.part2[6]) := by
  let r := V2K14MovingAffine18.part2[6]
  let s := (LargeSpectra.data7.complete LargeSpectra.valid7 LargeSpectra.unique7)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2326.groups R2326.strict
  · rw [show r.sourceIndex = 2370 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2326.tape R2326.word (canonical_masks LargeSpectra.data7 LargeSpectra.valid7 LargeSpectra.unique7 LargeSpectra.Tape007.bits LargeSpectra.Tape007.valid) R2326.groups
      R2326.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2326.weights by decide +kernel]
        exact R2326.endpoints_ok) (sorted_of_strict _ R2326.strict)

theorem row2327 : RowHistogram (V2K14MovingAffine18.part2[7]) := by
  let r := V2K14MovingAffine18.part2[7]
  let s := (LargeSpectra.data326.complete LargeSpectra.valid326 LargeSpectra.unique326)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2327.groups R2327.strict
  · rw [show r.sourceIndex = 2371 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2327.tape R2327.word (canonical_masks LargeSpectra.data326 LargeSpectra.valid326 LargeSpectra.unique326 LargeSpectra.Tape326.bits LargeSpectra.Tape326.valid) R2327.groups
      R2327.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2327.weights by decide +kernel]
        exact R2327.endpoints_ok) (sorted_of_strict _ R2327.strict)

theorem V2K14GroupRows290_covered : ∀ r ∈ V2K14MovingAffine18.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2320
  · exact row2321
  · exact row2322
  · exact row2323
  · exact row2324
  · exact row2325
  · exact row2326
  · exact row2327

end DistinctCycleLengths.V2K14Moving.GroupChecks
