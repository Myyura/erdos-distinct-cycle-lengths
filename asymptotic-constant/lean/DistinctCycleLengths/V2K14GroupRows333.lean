module
public import DistinctCycleLengths.V2K14MovingAffine20
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2664
public import DistinctCycleLengths.V2K14LargeTape055
public import DistinctCycleLengths.V2K14GroupEvidence2665
public import DistinctCycleLengths.V2K14MidShape104
public import DistinctCycleLengths.V2K14GroupEvidence2666
public import DistinctCycleLengths.V2K14GroupEvidence2667
public import DistinctCycleLengths.V2K14GroupEvidence2668
public import DistinctCycleLengths.V2K14LargeTape023
public import DistinctCycleLengths.V2K14GroupEvidence2669
public import DistinctCycleLengths.V2K14LargeTape070
public import DistinctCycleLengths.V2K14GroupEvidence2670
public import DistinctCycleLengths.V2K14LargeTape346
public import DistinctCycleLengths.V2K14GroupEvidence2671
public import DistinctCycleLengths.V2K14LargeTape374

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2664 : RowHistogram (V2K14MovingAffine20.part13[0]) := by
  let r := V2K14MovingAffine20.part13[0]
  let s := (LargeSpectra.data55.complete LargeSpectra.valid55 LargeSpectra.unique55)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2664.groups R2664.strict
  · rw [show r.sourceIndex = 2708 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2664.tape R2664.word (canonical_masks LargeSpectra.data55 LargeSpectra.valid55 LargeSpectra.unique55 LargeSpectra.Tape055.bits LargeSpectra.Tape055.valid) R2664.groups
      R2664.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2664.weights by decide +kernel]
        exact R2664.endpoints_ok) (sorted_of_strict _ R2664.strict)

theorem row2665 : RowHistogram (V2K14MovingAffine20.part13[1]) := by
  let r := V2K14MovingAffine20.part13[1]
  let s := MidSpectra.shape104
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2665.groups R2665.strict
  · rw [show r.sourceIndex = 2709 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2665.tape R2665.word (explicit_masks _) R2665.groups
      R2665.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2665.weights by decide +kernel]
        exact R2665.endpoints_ok) (sorted_of_strict _ R2665.strict)

theorem row2666 : RowHistogram (V2K14MovingAffine20.part13[2]) := by
  let r := V2K14MovingAffine20.part13[2]
  let s := MidSpectra.shape104
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2666.groups R2666.strict
  · rw [show r.sourceIndex = 2710 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2666.tape R2666.word (explicit_masks _) R2666.groups
      R2666.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2666.weights by decide +kernel]
        exact R2666.endpoints_ok) (sorted_of_strict _ R2666.strict)

theorem row2667 : RowHistogram (V2K14MovingAffine20.part13[3]) := by
  let r := V2K14MovingAffine20.part13[3]
  let s := MidSpectra.shape104
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2667.groups R2667.strict
  · rw [show r.sourceIndex = 2711 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2667.tape R2667.word (explicit_masks _) R2667.groups
      R2667.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2667.weights by decide +kernel]
        exact R2667.endpoints_ok) (sorted_of_strict _ R2667.strict)

theorem row2668 : RowHistogram (V2K14MovingAffine20.part13[4]) := by
  let r := V2K14MovingAffine20.part13[4]
  let s := (LargeSpectra.data23.complete LargeSpectra.valid23 LargeSpectra.unique23)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2668.groups R2668.strict
  · rw [show r.sourceIndex = 2712 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2668.tape R2668.word (canonical_masks LargeSpectra.data23 LargeSpectra.valid23 LargeSpectra.unique23 LargeSpectra.Tape023.bits LargeSpectra.Tape023.valid) R2668.groups
      R2668.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2668.weights by decide +kernel]
        exact R2668.endpoints_ok) (sorted_of_strict _ R2668.strict)

theorem row2669 : RowHistogram (V2K14MovingAffine20.part13[5]) := by
  let r := V2K14MovingAffine20.part13[5]
  let s := (LargeSpectra.data70.complete LargeSpectra.valid70 LargeSpectra.unique70)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2669.groups R2669.strict
  · rw [show r.sourceIndex = 2713 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2669.tape R2669.word (canonical_masks LargeSpectra.data70 LargeSpectra.valid70 LargeSpectra.unique70 LargeSpectra.Tape070.bits LargeSpectra.Tape070.valid) R2669.groups
      R2669.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2669.weights by decide +kernel]
        exact R2669.endpoints_ok) (sorted_of_strict _ R2669.strict)

theorem row2670 : RowHistogram (V2K14MovingAffine20.part13[6]) := by
  let r := V2K14MovingAffine20.part13[6]
  let s := (LargeSpectra.data346.complete LargeSpectra.valid346 LargeSpectra.unique346)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2670.groups R2670.strict
  · rw [show r.sourceIndex = 2714 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 4096 R2670.tape R2670.word (canonical_masks LargeSpectra.data346 LargeSpectra.valid346 LargeSpectra.unique346 LargeSpectra.Tape346.bits LargeSpectra.Tape346.valid) R2670.groups
      R2670.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2670.weights by decide +kernel]
        exact R2670.endpoints_ok) (sorted_of_strict _ R2670.strict)

theorem row2671 : RowHistogram (V2K14MovingAffine20.part13[7]) := by
  let r := V2K14MovingAffine20.part13[7]
  let s := (LargeSpectra.data374.complete LargeSpectra.valid374 LargeSpectra.unique374)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2671.groups R2671.strict
  · rw [show r.sourceIndex = 2715 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 16384 R2671.tape R2671.word (canonical_masks LargeSpectra.data374 LargeSpectra.valid374 LargeSpectra.unique374 LargeSpectra.Tape374.bits LargeSpectra.Tape374.valid) R2671.groups
      R2671.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2671.weights by decide +kernel]
        exact R2671.endpoints_ok) (sorted_of_strict _ R2671.strict)

theorem V2K14GroupRows333_covered : ∀ r ∈ V2K14MovingAffine20.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2664
  · exact row2665
  · exact row2666
  · exact row2667
  · exact row2668
  · exact row2669
  · exact row2670
  · exact row2671

end DistinctCycleLengths.V2K14Moving.GroupChecks
