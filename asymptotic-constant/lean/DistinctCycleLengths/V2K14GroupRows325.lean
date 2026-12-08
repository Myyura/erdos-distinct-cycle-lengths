module
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2600
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence2601
public import DistinctCycleLengths.V2K14LargeTape214
public import DistinctCycleLengths.V2K14GroupEvidence2602
public import DistinctCycleLengths.V2K14LargeTape083
public import DistinctCycleLengths.V2K14GroupEvidence2603
public import DistinctCycleLengths.V2K14GroupEvidence2604
public import DistinctCycleLengths.V2K14LargeTape318
public import DistinctCycleLengths.V2K14GroupEvidence2605
public import DistinctCycleLengths.V2K14LargeTape080
public import DistinctCycleLengths.V2K14GroupEvidence2606
public import DistinctCycleLengths.V2K14LargeTape185
public import DistinctCycleLengths.V2K14GroupEvidence2607
public import DistinctCycleLengths.V2K14LargeTape311

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2600 : RowHistogram (V2K14MovingAffine20.part5[0]) := by
  let r := V2K14MovingAffine20.part5[0]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2600.groups R2600.strict
  · rw [show r.sourceIndex = 2644 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2600.tape R2600.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2600.groups
      R2600.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2600.weights by decide +kernel]
        exact R2600.endpoints_ok) (sorted_of_strict _ R2600.strict)

theorem row2601 : RowHistogram (V2K14MovingAffine20.part5[1]) := by
  let r := V2K14MovingAffine20.part5[1]
  let s := (LargeSpectra.data214.complete LargeSpectra.valid214 LargeSpectra.unique214)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2601.groups R2601.strict
  · rw [show r.sourceIndex = 2645 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2601.tape R2601.word (canonical_masks LargeSpectra.data214 LargeSpectra.valid214 LargeSpectra.unique214 LargeSpectra.Tape214.bits LargeSpectra.Tape214.valid) R2601.groups
      R2601.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2601.weights by decide +kernel]
        exact R2601.endpoints_ok) (sorted_of_strict _ R2601.strict)

theorem row2602 : RowHistogram (V2K14MovingAffine20.part5[2]) := by
  let r := V2K14MovingAffine20.part5[2]
  let s := (LargeSpectra.data83.complete LargeSpectra.valid83 LargeSpectra.unique83)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2602.groups R2602.strict
  · rw [show r.sourceIndex = 2646 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2602.tape R2602.word (canonical_masks LargeSpectra.data83 LargeSpectra.valid83 LargeSpectra.unique83 LargeSpectra.Tape083.bits LargeSpectra.Tape083.valid) R2602.groups
      R2602.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2602.weights by decide +kernel]
        exact R2602.endpoints_ok) (sorted_of_strict _ R2602.strict)

theorem row2603 : RowHistogram (V2K14MovingAffine20.part5[3]) := by
  let r := V2K14MovingAffine20.part5[3]
  let s := (LargeSpectra.data83.complete LargeSpectra.valid83 LargeSpectra.unique83)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2603.groups R2603.strict
  · rw [show r.sourceIndex = 2647 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2603.tape R2603.word (canonical_masks LargeSpectra.data83 LargeSpectra.valid83 LargeSpectra.unique83 LargeSpectra.Tape083.bits LargeSpectra.Tape083.valid) R2603.groups
      R2603.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2603.weights by decide +kernel]
        exact R2603.endpoints_ok) (sorted_of_strict _ R2603.strict)

theorem row2604 : RowHistogram (V2K14MovingAffine20.part5[4]) := by
  let r := V2K14MovingAffine20.part5[4]
  let s := (LargeSpectra.data318.complete LargeSpectra.valid318 LargeSpectra.unique318)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2604.groups R2604.strict
  · rw [show r.sourceIndex = 2648 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2604.tape R2604.word (canonical_masks LargeSpectra.data318 LargeSpectra.valid318 LargeSpectra.unique318 LargeSpectra.Tape318.bits LargeSpectra.Tape318.valid) R2604.groups
      R2604.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2604.weights by decide +kernel]
        exact R2604.endpoints_ok) (sorted_of_strict _ R2604.strict)

theorem row2605 : RowHistogram (V2K14MovingAffine20.part5[5]) := by
  let r := V2K14MovingAffine20.part5[5]
  let s := (LargeSpectra.data80.complete LargeSpectra.valid80 LargeSpectra.unique80)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2605.groups R2605.strict
  · rw [show r.sourceIndex = 2649 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2605.tape R2605.word (canonical_masks LargeSpectra.data80 LargeSpectra.valid80 LargeSpectra.unique80 LargeSpectra.Tape080.bits LargeSpectra.Tape080.valid) R2605.groups
      R2605.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2605.weights by decide +kernel]
        exact R2605.endpoints_ok) (sorted_of_strict _ R2605.strict)

theorem row2606 : RowHistogram (V2K14MovingAffine20.part5[6]) := by
  let r := V2K14MovingAffine20.part5[6]
  let s := (LargeSpectra.data185.complete LargeSpectra.valid185 LargeSpectra.unique185)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2606.groups R2606.strict
  · rw [show r.sourceIndex = 2650 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2606.tape R2606.word (canonical_masks LargeSpectra.data185 LargeSpectra.valid185 LargeSpectra.unique185 LargeSpectra.Tape185.bits LargeSpectra.Tape185.valid) R2606.groups
      R2606.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2606.weights by decide +kernel]
        exact R2606.endpoints_ok) (sorted_of_strict _ R2606.strict)

theorem row2607 : RowHistogram (V2K14MovingAffine20.part5[7]) := by
  let r := V2K14MovingAffine20.part5[7]
  let s := (LargeSpectra.data311.complete LargeSpectra.valid311 LargeSpectra.unique311)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2607.groups R2607.strict
  · rw [show r.sourceIndex = 2651 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2607.tape R2607.word (canonical_masks LargeSpectra.data311 LargeSpectra.valid311 LargeSpectra.unique311 LargeSpectra.Tape311.bits LargeSpectra.Tape311.valid) R2607.groups
      R2607.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2607.weights by decide +kernel]
        exact R2607.endpoints_ok) (sorted_of_strict _ R2607.strict)

theorem V2K14GroupRows325_covered : ∀ r ∈ V2K14MovingAffine20.part5, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2600
  · exact row2601
  · exact row2602
  · exact row2603
  · exact row2604
  · exact row2605
  · exact row2606
  · exact row2607

end DistinctCycleLengths.V2K14Moving.GroupChecks
