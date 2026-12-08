module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2704
public import DistinctCycleLengths.V2K14LargeTape045
public import DistinctCycleLengths.V2K14GroupEvidence2705
public import DistinctCycleLengths.V2K14LargeTape298
public import DistinctCycleLengths.V2K14GroupEvidence2706
public import DistinctCycleLengths.V2K14MidShape095
public import DistinctCycleLengths.V2K14GroupEvidence2707
public import DistinctCycleLengths.V2K14MidShape101
public import DistinctCycleLengths.V2K14GroupEvidence2708
public import DistinctCycleLengths.V2K14LargeTape089
public import DistinctCycleLengths.V2K14GroupEvidence2709
public import DistinctCycleLengths.V2K14LargeTape021
public import DistinctCycleLengths.V2K14GroupEvidence2710
public import DistinctCycleLengths.V2K14LargeTape163
public import DistinctCycleLengths.V2K14GroupEvidence2711
public import DistinctCycleLengths.V2K14MidShape096

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2704 : RowHistogram (V2K14MovingAffine21.part2[0]) := by
  let r := V2K14MovingAffine21.part2[0]
  let s := (LargeSpectra.data45.complete LargeSpectra.valid45 LargeSpectra.unique45)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2704.groups R2704.strict
  · rw [show r.sourceIndex = 2748 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2704.tape R2704.word (canonical_masks LargeSpectra.data45 LargeSpectra.valid45 LargeSpectra.unique45 LargeSpectra.Tape045.bits LargeSpectra.Tape045.valid) R2704.groups
      R2704.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2704.weights by decide +kernel]
        exact R2704.endpoints_ok) (sorted_of_strict _ R2704.strict)

theorem row2705 : RowHistogram (V2K14MovingAffine21.part2[1]) := by
  let r := V2K14MovingAffine21.part2[1]
  let s := (LargeSpectra.data298.complete LargeSpectra.valid298 LargeSpectra.unique298)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2705.groups R2705.strict
  · rw [show r.sourceIndex = 2749 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2705.tape R2705.word (canonical_masks LargeSpectra.data298 LargeSpectra.valid298 LargeSpectra.unique298 LargeSpectra.Tape298.bits LargeSpectra.Tape298.valid) R2705.groups
      R2705.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2705.weights by decide +kernel]
        exact R2705.endpoints_ok) (sorted_of_strict _ R2705.strict)

theorem row2706 : RowHistogram (V2K14MovingAffine21.part2[2]) := by
  let r := V2K14MovingAffine21.part2[2]
  let s := MidSpectra.shape95
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2706.groups R2706.strict
  · rw [show r.sourceIndex = 2750 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2706.tape R2706.word (explicit_masks _) R2706.groups
      R2706.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2706.weights by decide +kernel]
        exact R2706.endpoints_ok) (sorted_of_strict _ R2706.strict)

theorem row2707 : RowHistogram (V2K14MovingAffine21.part2[3]) := by
  let r := V2K14MovingAffine21.part2[3]
  let s := MidSpectra.shape101
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2707.groups R2707.strict
  · rw [show r.sourceIndex = 2751 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2707.tape R2707.word (explicit_masks _) R2707.groups
      R2707.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2707.weights by decide +kernel]
        exact R2707.endpoints_ok) (sorted_of_strict _ R2707.strict)

theorem row2708 : RowHistogram (V2K14MovingAffine21.part2[4]) := by
  let r := V2K14MovingAffine21.part2[4]
  let s := (LargeSpectra.data89.complete LargeSpectra.valid89 LargeSpectra.unique89)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2708.groups R2708.strict
  · rw [show r.sourceIndex = 2752 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2708.tape R2708.word (canonical_masks LargeSpectra.data89 LargeSpectra.valid89 LargeSpectra.unique89 LargeSpectra.Tape089.bits LargeSpectra.Tape089.valid) R2708.groups
      R2708.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2708.weights by decide +kernel]
        exact R2708.endpoints_ok) (sorted_of_strict _ R2708.strict)

theorem row2709 : RowHistogram (V2K14MovingAffine21.part2[5]) := by
  let r := V2K14MovingAffine21.part2[5]
  let s := (LargeSpectra.data21.complete LargeSpectra.valid21 LargeSpectra.unique21)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2709.groups R2709.strict
  · rw [show r.sourceIndex = 2753 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2709.tape R2709.word (canonical_masks LargeSpectra.data21 LargeSpectra.valid21 LargeSpectra.unique21 LargeSpectra.Tape021.bits LargeSpectra.Tape021.valid) R2709.groups
      R2709.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2709.weights by decide +kernel]
        exact R2709.endpoints_ok) (sorted_of_strict _ R2709.strict)

theorem row2710 : RowHistogram (V2K14MovingAffine21.part2[6]) := by
  let r := V2K14MovingAffine21.part2[6]
  let s := (LargeSpectra.data163.complete LargeSpectra.valid163 LargeSpectra.unique163)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2710.groups R2710.strict
  · rw [show r.sourceIndex = 2754 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2710.tape R2710.word (canonical_masks LargeSpectra.data163 LargeSpectra.valid163 LargeSpectra.unique163 LargeSpectra.Tape163.bits LargeSpectra.Tape163.valid) R2710.groups
      R2710.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2710.weights by decide +kernel]
        exact R2710.endpoints_ok) (sorted_of_strict _ R2710.strict)

theorem row2711 : RowHistogram (V2K14MovingAffine21.part2[7]) := by
  let r := V2K14MovingAffine21.part2[7]
  let s := MidSpectra.shape96
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2711.groups R2711.strict
  · rw [show r.sourceIndex = 2755 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2711.tape R2711.word (explicit_masks _) R2711.groups
      R2711.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2711.weights by decide +kernel]
        exact R2711.endpoints_ok) (sorted_of_strict _ R2711.strict)

theorem V2K14GroupRows338_covered : ∀ r ∈ V2K14MovingAffine21.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2704
  · exact row2705
  · exact row2706
  · exact row2707
  · exact row2708
  · exact row2709
  · exact row2710
  · exact row2711

end DistinctCycleLengths.V2K14Moving.GroupChecks
