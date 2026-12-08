module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2776
public import DistinctCycleLengths.V2K14MidShape128
public import DistinctCycleLengths.V2K14GroupEvidence2777
public import DistinctCycleLengths.V2K14LargeTape359
public import DistinctCycleLengths.V2K14GroupEvidence2778
public import DistinctCycleLengths.V2K14MidShape127
public import DistinctCycleLengths.V2K14GroupEvidence2779
public import DistinctCycleLengths.V2K14LargeTape365
public import DistinctCycleLengths.V2K14GroupEvidence2780
public import DistinctCycleLengths.V2K14GroupEvidence2781
public import DistinctCycleLengths.V2K14LargeTape084
public import DistinctCycleLengths.V2K14GroupEvidence2782
public import DistinctCycleLengths.V2K14LargeTape213
public import DistinctCycleLengths.V2K14GroupEvidence2783

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2776 : RowHistogram (V2K14MovingAffine21.part11[0]) := by
  let r := V2K14MovingAffine21.part11[0]
  let s := MidSpectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2776.groups R2776.strict
  · rw [show r.sourceIndex = 2820 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2776.tape R2776.word (explicit_masks _) R2776.groups
      R2776.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2776.weights by decide +kernel]
        exact R2776.endpoints_ok) (sorted_of_strict _ R2776.strict)

theorem row2777 : RowHistogram (V2K14MovingAffine21.part11[1]) := by
  let r := V2K14MovingAffine21.part11[1]
  let s := (LargeSpectra.data359.complete LargeSpectra.valid359 LargeSpectra.unique359)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2777.groups R2777.strict
  · rw [show r.sourceIndex = 2821 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 8192 R2777.tape R2777.word (canonical_masks LargeSpectra.data359 LargeSpectra.valid359 LargeSpectra.unique359 LargeSpectra.Tape359.bits LargeSpectra.Tape359.valid) R2777.groups
      R2777.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2777.weights by decide +kernel]
        exact R2777.endpoints_ok) (sorted_of_strict _ R2777.strict)

theorem row2778 : RowHistogram (V2K14MovingAffine21.part11[2]) := by
  let r := V2K14MovingAffine21.part11[2]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2778.groups R2778.strict
  · rw [show r.sourceIndex = 2822 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2778.tape R2778.word (explicit_masks _) R2778.groups
      R2778.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2778.weights by decide +kernel]
        exact R2778.endpoints_ok) (sorted_of_strict _ R2778.strict)

theorem row2779 : RowHistogram (V2K14MovingAffine21.part11[3]) := by
  let r := V2K14MovingAffine21.part11[3]
  let s := (LargeSpectra.data365.complete LargeSpectra.valid365 LargeSpectra.unique365)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2779.groups R2779.strict
  · rw [show r.sourceIndex = 2823 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 8192 R2779.tape R2779.word (canonical_masks LargeSpectra.data365 LargeSpectra.valid365 LargeSpectra.unique365 LargeSpectra.Tape365.bits LargeSpectra.Tape365.valid) R2779.groups
      R2779.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2779.weights by decide +kernel]
        exact R2779.endpoints_ok) (sorted_of_strict _ R2779.strict)

theorem row2780 : RowHistogram (V2K14MovingAffine21.part11[4]) := by
  let r := V2K14MovingAffine21.part11[4]
  let s := (LargeSpectra.data365.complete LargeSpectra.valid365 LargeSpectra.unique365)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2780.groups R2780.strict
  · rw [show r.sourceIndex = 2824 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 8192 R2780.tape R2780.word (canonical_masks LargeSpectra.data365 LargeSpectra.valid365 LargeSpectra.unique365 LargeSpectra.Tape365.bits LargeSpectra.Tape365.valid) R2780.groups
      R2780.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2780.weights by decide +kernel]
        exact R2780.endpoints_ok) (sorted_of_strict _ R2780.strict)

theorem row2781 : RowHistogram (V2K14MovingAffine21.part11[5]) := by
  let r := V2K14MovingAffine21.part11[5]
  let s := (LargeSpectra.data84.complete LargeSpectra.valid84 LargeSpectra.unique84)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2781.groups R2781.strict
  · rw [show r.sourceIndex = 2825 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2781.tape R2781.word (canonical_masks LargeSpectra.data84 LargeSpectra.valid84 LargeSpectra.unique84 LargeSpectra.Tape084.bits LargeSpectra.Tape084.valid) R2781.groups
      R2781.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2781.weights by decide +kernel]
        exact R2781.endpoints_ok) (sorted_of_strict _ R2781.strict)

theorem row2782 : RowHistogram (V2K14MovingAffine21.part11[6]) := by
  let r := V2K14MovingAffine21.part11[6]
  let s := (LargeSpectra.data213.complete LargeSpectra.valid213 LargeSpectra.unique213)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2782.groups R2782.strict
  · rw [show r.sourceIndex = 2826 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2782.tape R2782.word (canonical_masks LargeSpectra.data213 LargeSpectra.valid213 LargeSpectra.unique213 LargeSpectra.Tape213.bits LargeSpectra.Tape213.valid) R2782.groups
      R2782.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2782.weights by decide +kernel]
        exact R2782.endpoints_ok) (sorted_of_strict _ R2782.strict)

theorem row2783 : RowHistogram (V2K14MovingAffine21.part11[7]) := by
  let r := V2K14MovingAffine21.part11[7]
  let s := MidSpectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2783.groups R2783.strict
  · rw [show r.sourceIndex = 2827 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 171 R2783.tape R2783.word (explicit_masks _) R2783.groups
      R2783.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2783.weights by decide +kernel]
        exact R2783.endpoints_ok) (sorted_of_strict _ R2783.strict)

theorem V2K14GroupRows347_covered : ∀ r ∈ V2K14MovingAffine21.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2776
  · exact row2777
  · exact row2778
  · exact row2779
  · exact row2780
  · exact row2781
  · exact row2782
  · exact row2783

end DistinctCycleLengths.V2K14Moving.GroupChecks
