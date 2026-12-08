module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2760
public import DistinctCycleLengths.V2K14MidShape078
public import DistinctCycleLengths.V2K14GroupEvidence2761
public import DistinctCycleLengths.V2K14MidShape082
public import DistinctCycleLengths.V2K14GroupEvidence2762
public import DistinctCycleLengths.V2K14LargeTape174
public import DistinctCycleLengths.V2K14GroupEvidence2763
public import DistinctCycleLengths.V2K14LargeTape170
public import DistinctCycleLengths.V2K14GroupEvidence2764
public import DistinctCycleLengths.V2K14LargeTape079
public import DistinctCycleLengths.V2K14GroupEvidence2765
public import DistinctCycleLengths.V2K14GroupEvidence2766
public import DistinctCycleLengths.V2K14GroupEvidence2767
public import DistinctCycleLengths.V2K14LargeTape213

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2760 : RowHistogram (V2K14MovingAffine21.part9[0]) := by
  let r := V2K14MovingAffine21.part9[0]
  let s := MidSpectra.shape78
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2760.groups R2760.strict
  · rw [show r.sourceIndex = 2804 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2760.tape R2760.word (explicit_masks _) R2760.groups
      R2760.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2760.weights by decide +kernel]
        exact R2760.endpoints_ok) (sorted_of_strict _ R2760.strict)

theorem row2761 : RowHistogram (V2K14MovingAffine21.part9[1]) := by
  let r := V2K14MovingAffine21.part9[1]
  let s := MidSpectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2761.groups R2761.strict
  · rw [show r.sourceIndex = 2805 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2761.tape R2761.word (explicit_masks _) R2761.groups
      R2761.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2761.weights by decide +kernel]
        exact R2761.endpoints_ok) (sorted_of_strict _ R2761.strict)

theorem row2762 : RowHistogram (V2K14MovingAffine21.part9[2]) := by
  let r := V2K14MovingAffine21.part9[2]
  let s := (LargeSpectra.data174.complete LargeSpectra.valid174 LargeSpectra.unique174)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2762.groups R2762.strict
  · rw [show r.sourceIndex = 2806 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2762.tape R2762.word (canonical_masks LargeSpectra.data174 LargeSpectra.valid174 LargeSpectra.unique174 LargeSpectra.Tape174.bits LargeSpectra.Tape174.valid) R2762.groups
      R2762.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2762.weights by decide +kernel]
        exact R2762.endpoints_ok) (sorted_of_strict _ R2762.strict)

theorem row2763 : RowHistogram (V2K14MovingAffine21.part9[3]) := by
  let r := V2K14MovingAffine21.part9[3]
  let s := (LargeSpectra.data170.complete LargeSpectra.valid170 LargeSpectra.unique170)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2763.groups R2763.strict
  · rw [show r.sourceIndex = 2807 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2763.tape R2763.word (canonical_masks LargeSpectra.data170 LargeSpectra.valid170 LargeSpectra.unique170 LargeSpectra.Tape170.bits LargeSpectra.Tape170.valid) R2763.groups
      R2763.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2763.weights by decide +kernel]
        exact R2763.endpoints_ok) (sorted_of_strict _ R2763.strict)

theorem row2764 : RowHistogram (V2K14MovingAffine21.part9[4]) := by
  let r := V2K14MovingAffine21.part9[4]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2764.groups R2764.strict
  · rw [show r.sourceIndex = 2808 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2764.tape R2764.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2764.groups
      R2764.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2764.weights by decide +kernel]
        exact R2764.endpoints_ok) (sorted_of_strict _ R2764.strict)

theorem row2765 : RowHistogram (V2K14MovingAffine21.part9[5]) := by
  let r := V2K14MovingAffine21.part9[5]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2765.groups R2765.strict
  · rw [show r.sourceIndex = 2809 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2765.tape R2765.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2765.groups
      R2765.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2765.weights by decide +kernel]
        exact R2765.endpoints_ok) (sorted_of_strict _ R2765.strict)

theorem row2766 : RowHistogram (V2K14MovingAffine21.part9[6]) := by
  let r := V2K14MovingAffine21.part9[6]
  let s := (LargeSpectra.data79.complete LargeSpectra.valid79 LargeSpectra.unique79)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2766.groups R2766.strict
  · rw [show r.sourceIndex = 2810 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2766.tape R2766.word (canonical_masks LargeSpectra.data79 LargeSpectra.valid79 LargeSpectra.unique79 LargeSpectra.Tape079.bits LargeSpectra.Tape079.valid) R2766.groups
      R2766.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2766.weights by decide +kernel]
        exact R2766.endpoints_ok) (sorted_of_strict _ R2766.strict)

theorem row2767 : RowHistogram (V2K14MovingAffine21.part9[7]) := by
  let r := V2K14MovingAffine21.part9[7]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2767.groups R2767.strict
  · rw [show r.sourceIndex = 2811 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2767.tape R2767.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R2767.groups
      R2767.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2767.weights by decide +kernel]
        exact R2767.endpoints_ok) (sorted_of_strict _ R2767.strict)

theorem V2K14GroupRows345_covered : ∀ r ∈ V2K14MovingAffine21.part9, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2760
  · exact row2761
  · exact row2762
  · exact row2763
  · exact row2764
  · exact row2765
  · exact row2766
  · exact row2767

end DistinctCycleLengths.V2K14Moving.GroupChecks
