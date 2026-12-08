module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2752
public import DistinctCycleLengths.V2K14LargeTape091
public import DistinctCycleLengths.V2K14GroupEvidence2753
public import DistinctCycleLengths.V2K14LargeTape171
public import DistinctCycleLengths.V2K14GroupEvidence2754
public import DistinctCycleLengths.V2K14LargeTape087
public import DistinctCycleLengths.V2K14GroupEvidence2755
public import DistinctCycleLengths.V2K14LargeTape094
public import DistinctCycleLengths.V2K14GroupEvidence2756
public import DistinctCycleLengths.V2K14MidShape100
public import DistinctCycleLengths.V2K14GroupEvidence2757
public import DistinctCycleLengths.V2K14LargeTape073
public import DistinctCycleLengths.V2K14GroupEvidence2758
public import DistinctCycleLengths.V2K14LargeTape039
public import DistinctCycleLengths.V2K14GroupEvidence2759
public import DistinctCycleLengths.V2K14MidShape118

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2752 : RowHistogram (V2K14MovingAffine21.part8[0]) := by
  let r := V2K14MovingAffine21.part8[0]
  let s := (LargeSpectra.data91.complete LargeSpectra.valid91 LargeSpectra.unique91)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2752.groups R2752.strict
  · rw [show r.sourceIndex = 2796 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2752.tape R2752.word (canonical_masks LargeSpectra.data91 LargeSpectra.valid91 LargeSpectra.unique91 LargeSpectra.Tape091.bits LargeSpectra.Tape091.valid) R2752.groups
      R2752.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2752.weights by decide +kernel]
        exact R2752.endpoints_ok) (sorted_of_strict _ R2752.strict)

theorem row2753 : RowHistogram (V2K14MovingAffine21.part8[1]) := by
  let r := V2K14MovingAffine21.part8[1]
  let s := (LargeSpectra.data171.complete LargeSpectra.valid171 LargeSpectra.unique171)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2753.groups R2753.strict
  · rw [show r.sourceIndex = 2797 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2753.tape R2753.word (canonical_masks LargeSpectra.data171 LargeSpectra.valid171 LargeSpectra.unique171 LargeSpectra.Tape171.bits LargeSpectra.Tape171.valid) R2753.groups
      R2753.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2753.weights by decide +kernel]
        exact R2753.endpoints_ok) (sorted_of_strict _ R2753.strict)

theorem row2754 : RowHistogram (V2K14MovingAffine21.part8[2]) := by
  let r := V2K14MovingAffine21.part8[2]
  let s := (LargeSpectra.data87.complete LargeSpectra.valid87 LargeSpectra.unique87)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2754.groups R2754.strict
  · rw [show r.sourceIndex = 2798 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2754.tape R2754.word (canonical_masks LargeSpectra.data87 LargeSpectra.valid87 LargeSpectra.unique87 LargeSpectra.Tape087.bits LargeSpectra.Tape087.valid) R2754.groups
      R2754.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2754.weights by decide +kernel]
        exact R2754.endpoints_ok) (sorted_of_strict _ R2754.strict)

theorem row2755 : RowHistogram (V2K14MovingAffine21.part8[3]) := by
  let r := V2K14MovingAffine21.part8[3]
  let s := (LargeSpectra.data94.complete LargeSpectra.valid94 LargeSpectra.unique94)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2755.groups R2755.strict
  · rw [show r.sourceIndex = 2799 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2755.tape R2755.word (canonical_masks LargeSpectra.data94 LargeSpectra.valid94 LargeSpectra.unique94 LargeSpectra.Tape094.bits LargeSpectra.Tape094.valid) R2755.groups
      R2755.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R2755.weights by decide +kernel]
        exact R2755.endpoints_ok) (sorted_of_strict _ R2755.strict)

theorem row2756 : RowHistogram (V2K14MovingAffine21.part8[4]) := by
  let r := V2K14MovingAffine21.part8[4]
  let s := MidSpectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2756.groups R2756.strict
  · rw [show r.sourceIndex = 2800 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2756.tape R2756.word (explicit_masks _) R2756.groups
      R2756.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2756.weights by decide +kernel]
        exact R2756.endpoints_ok) (sorted_of_strict _ R2756.strict)

theorem row2757 : RowHistogram (V2K14MovingAffine21.part8[5]) := by
  let r := V2K14MovingAffine21.part8[5]
  let s := (LargeSpectra.data73.complete LargeSpectra.valid73 LargeSpectra.unique73)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2757.groups R2757.strict
  · rw [show r.sourceIndex = 2801 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2757.tape R2757.word (canonical_masks LargeSpectra.data73 LargeSpectra.valid73 LargeSpectra.unique73 LargeSpectra.Tape073.bits LargeSpectra.Tape073.valid) R2757.groups
      R2757.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2757.weights by decide +kernel]
        exact R2757.endpoints_ok) (sorted_of_strict _ R2757.strict)

theorem row2758 : RowHistogram (V2K14MovingAffine21.part8[6]) := by
  let r := V2K14MovingAffine21.part8[6]
  let s := (LargeSpectra.data39.complete LargeSpectra.valid39 LargeSpectra.unique39)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2758.groups R2758.strict
  · rw [show r.sourceIndex = 2802 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2758.tape R2758.word (canonical_masks LargeSpectra.data39 LargeSpectra.valid39 LargeSpectra.unique39 LargeSpectra.Tape039.bits LargeSpectra.Tape039.valid) R2758.groups
      R2758.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2758.weights by decide +kernel]
        exact R2758.endpoints_ok) (sorted_of_strict _ R2758.strict)

theorem row2759 : RowHistogram (V2K14MovingAffine21.part8[7]) := by
  let r := V2K14MovingAffine21.part8[7]
  let s := MidSpectra.shape118
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2759.groups R2759.strict
  · rw [show r.sourceIndex = 2803 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2759.tape R2759.word (explicit_masks _) R2759.groups
      R2759.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2759.weights by decide +kernel]
        exact R2759.endpoints_ok) (sorted_of_strict _ R2759.strict)

theorem V2K14GroupRows344_covered : ∀ r ∈ V2K14MovingAffine21.part8, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2752
  · exact row2753
  · exact row2754
  · exact row2755
  · exact row2756
  · exact row2757
  · exact row2758
  · exact row2759

end DistinctCycleLengths.V2K14Moving.GroupChecks
