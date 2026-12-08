module
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2512
public import DistinctCycleLengths.V2K14LargeTape023
public import DistinctCycleLengths.V2K14GroupEvidence2513
public import DistinctCycleLengths.V2K14MidShape028
public import DistinctCycleLengths.V2K14GroupEvidence2514
public import DistinctCycleLengths.V2K14MidShape025
public import DistinctCycleLengths.V2K14GroupEvidence2515
public import DistinctCycleLengths.V2K14MidShape029
public import DistinctCycleLengths.V2K14GroupEvidence2516
public import DistinctCycleLengths.V2K14MidShape108
public import DistinctCycleLengths.V2K14GroupEvidence2517
public import DistinctCycleLengths.V2K14MidShape047
public import DistinctCycleLengths.V2K14GroupEvidence2518
public import DistinctCycleLengths.V2K14MidShape033
public import DistinctCycleLengths.V2K14GroupEvidence2519
public import DistinctCycleLengths.V2K14LargeTape043

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2512 : RowHistogram (V2K14MovingAffine19.part10[0]) := by
  let r := V2K14MovingAffine19.part10[0]
  let s := (LargeSpectra.data23.complete LargeSpectra.valid23 LargeSpectra.unique23)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2512.groups R2512.strict
  · rw [show r.sourceIndex = 2556 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2512.tape R2512.word (canonical_masks LargeSpectra.data23 LargeSpectra.valid23 LargeSpectra.unique23 LargeSpectra.Tape023.bits LargeSpectra.Tape023.valid) R2512.groups
      R2512.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2512.weights by decide +kernel]
        exact R2512.endpoints_ok) (sorted_of_strict _ R2512.strict)

theorem row2513 : RowHistogram (V2K14MovingAffine19.part10[1]) := by
  let r := V2K14MovingAffine19.part10[1]
  let s := MidSpectra.shape28
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2513.groups R2513.strict
  · rw [show r.sourceIndex = 2557 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 204 R2513.tape R2513.word (explicit_masks _) R2513.groups
      R2513.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2513.weights by decide +kernel]
        exact R2513.endpoints_ok) (sorted_of_strict _ R2513.strict)

theorem row2514 : RowHistogram (V2K14MovingAffine19.part10[2]) := by
  let r := V2K14MovingAffine19.part10[2]
  let s := MidSpectra.shape25
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2514.groups R2514.strict
  · rw [show r.sourceIndex = 2558 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 94 R2514.tape R2514.word (explicit_masks _) R2514.groups
      R2514.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2514.weights by decide +kernel]
        exact R2514.endpoints_ok) (sorted_of_strict _ R2514.strict)

theorem row2515 : RowHistogram (V2K14MovingAffine19.part10[3]) := by
  let r := V2K14MovingAffine19.part10[3]
  let s := MidSpectra.shape29
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2515.groups R2515.strict
  · rw [show r.sourceIndex = 2559 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 209 R2515.tape R2515.word (explicit_masks _) R2515.groups
      R2515.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2515.weights by decide +kernel]
        exact R2515.endpoints_ok) (sorted_of_strict _ R2515.strict)

theorem row2516 : RowHistogram (V2K14MovingAffine19.part10[4]) := by
  let r := V2K14MovingAffine19.part10[4]
  let s := MidSpectra.shape108
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2516.groups R2516.strict
  · rw [show r.sourceIndex = 2560 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2516.tape R2516.word (explicit_masks _) R2516.groups
      R2516.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2516.weights by decide +kernel]
        exact R2516.endpoints_ok) (sorted_of_strict _ R2516.strict)

theorem row2517 : RowHistogram (V2K14MovingAffine19.part10[5]) := by
  let r := V2K14MovingAffine19.part10[5]
  let s := MidSpectra.shape47
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2517.groups R2517.strict
  · rw [show r.sourceIndex = 2561 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 204 R2517.tape R2517.word (explicit_masks _) R2517.groups
      R2517.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2517.weights by decide +kernel]
        exact R2517.endpoints_ok) (sorted_of_strict _ R2517.strict)

theorem row2518 : RowHistogram (V2K14MovingAffine19.part10[6]) := by
  let r := V2K14MovingAffine19.part10[6]
  let s := MidSpectra.shape33
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2518.groups R2518.strict
  · rw [show r.sourceIndex = 2562 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 213 R2518.tape R2518.word (explicit_masks _) R2518.groups
      R2518.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2518.weights by decide +kernel]
        exact R2518.endpoints_ok) (sorted_of_strict _ R2518.strict)

theorem row2519 : RowHistogram (V2K14MovingAffine19.part10[7]) := by
  let r := V2K14MovingAffine19.part10[7]
  let s := (LargeSpectra.data43.complete LargeSpectra.valid43 LargeSpectra.unique43)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2519.groups R2519.strict
  · rw [show r.sourceIndex = 2563 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2519.tape R2519.word (canonical_masks LargeSpectra.data43 LargeSpectra.valid43 LargeSpectra.unique43 LargeSpectra.Tape043.bits LargeSpectra.Tape043.valid) R2519.groups
      R2519.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2519.weights by decide +kernel]
        exact R2519.endpoints_ok) (sorted_of_strict _ R2519.strict)

theorem V2K14GroupRows314_covered : ∀ r ∈ V2K14MovingAffine19.part10, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2512
  · exact row2513
  · exact row2514
  · exact row2515
  · exact row2516
  · exact row2517
  · exact row2518
  · exact row2519

end DistinctCycleLengths.V2K14Moving.GroupChecks
