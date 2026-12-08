module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2736
public import DistinctCycleLengths.V2K14LargeTape300
public import DistinctCycleLengths.V2K14GroupEvidence2737
public import DistinctCycleLengths.V2K14MidShape083
public import DistinctCycleLengths.V2K14GroupEvidence2738
public import DistinctCycleLengths.V2K14LargeTape048
public import DistinctCycleLengths.V2K14GroupEvidence2739
public import DistinctCycleLengths.V2K14LargeTape182
public import DistinctCycleLengths.V2K14GroupEvidence2740
public import DistinctCycleLengths.V2K14MidShape119
public import DistinctCycleLengths.V2K14GroupEvidence2741
public import DistinctCycleLengths.V2K14LargeTape054
public import DistinctCycleLengths.V2K14GroupEvidence2742
public import DistinctCycleLengths.V2K14LargeTape065
public import DistinctCycleLengths.V2K14GroupEvidence2743
public import DistinctCycleLengths.V2K14LargeTape100

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2736 : RowHistogram (V2K14MovingAffine21.part6[0]) := by
  let r := V2K14MovingAffine21.part6[0]
  let s := (LargeSpectra.data300.complete LargeSpectra.valid300 LargeSpectra.unique300)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2736.groups R2736.strict
  · rw [show r.sourceIndex = 2780 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2736.tape R2736.word (canonical_masks LargeSpectra.data300 LargeSpectra.valid300 LargeSpectra.unique300 LargeSpectra.Tape300.bits LargeSpectra.Tape300.valid) R2736.groups
      R2736.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2736.weights by decide +kernel]
        exact R2736.endpoints_ok) (sorted_of_strict _ R2736.strict)

theorem row2737 : RowHistogram (V2K14MovingAffine21.part6[1]) := by
  let r := V2K14MovingAffine21.part6[1]
  let s := MidSpectra.shape83
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2737.groups R2737.strict
  · rw [show r.sourceIndex = 2781 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2737.tape R2737.word (explicit_masks _) R2737.groups
      R2737.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2737.weights by decide +kernel]
        exact R2737.endpoints_ok) (sorted_of_strict _ R2737.strict)

theorem row2738 : RowHistogram (V2K14MovingAffine21.part6[2]) := by
  let r := V2K14MovingAffine21.part6[2]
  let s := (LargeSpectra.data48.complete LargeSpectra.valid48 LargeSpectra.unique48)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2738.groups R2738.strict
  · rw [show r.sourceIndex = 2782 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2738.tape R2738.word (canonical_masks LargeSpectra.data48 LargeSpectra.valid48 LargeSpectra.unique48 LargeSpectra.Tape048.bits LargeSpectra.Tape048.valid) R2738.groups
      R2738.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2738.weights by decide +kernel]
        exact R2738.endpoints_ok) (sorted_of_strict _ R2738.strict)

theorem row2739 : RowHistogram (V2K14MovingAffine21.part6[3]) := by
  let r := V2K14MovingAffine21.part6[3]
  let s := (LargeSpectra.data182.complete LargeSpectra.valid182 LargeSpectra.unique182)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2739.groups R2739.strict
  · rw [show r.sourceIndex = 2783 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2739.tape R2739.word (canonical_masks LargeSpectra.data182 LargeSpectra.valid182 LargeSpectra.unique182 LargeSpectra.Tape182.bits LargeSpectra.Tape182.valid) R2739.groups
      R2739.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2739.weights by decide +kernel]
        exact R2739.endpoints_ok) (sorted_of_strict _ R2739.strict)

theorem row2740 : RowHistogram (V2K14MovingAffine21.part6[4]) := by
  let r := V2K14MovingAffine21.part6[4]
  let s := MidSpectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2740.groups R2740.strict
  · rw [show r.sourceIndex = 2784 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2740.tape R2740.word (explicit_masks _) R2740.groups
      R2740.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2740.weights by decide +kernel]
        exact R2740.endpoints_ok) (sorted_of_strict _ R2740.strict)

theorem row2741 : RowHistogram (V2K14MovingAffine21.part6[5]) := by
  let r := V2K14MovingAffine21.part6[5]
  let s := (LargeSpectra.data54.complete LargeSpectra.valid54 LargeSpectra.unique54)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2741.groups R2741.strict
  · rw [show r.sourceIndex = 2785 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2741.tape R2741.word (canonical_masks LargeSpectra.data54 LargeSpectra.valid54 LargeSpectra.unique54 LargeSpectra.Tape054.bits LargeSpectra.Tape054.valid) R2741.groups
      R2741.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2741.weights by decide +kernel]
        exact R2741.endpoints_ok) (sorted_of_strict _ R2741.strict)

theorem row2742 : RowHistogram (V2K14MovingAffine21.part6[6]) := by
  let r := V2K14MovingAffine21.part6[6]
  let s := (LargeSpectra.data65.complete LargeSpectra.valid65 LargeSpectra.unique65)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2742.groups R2742.strict
  · rw [show r.sourceIndex = 2786 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2742.tape R2742.word (canonical_masks LargeSpectra.data65 LargeSpectra.valid65 LargeSpectra.unique65 LargeSpectra.Tape065.bits LargeSpectra.Tape065.valid) R2742.groups
      R2742.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2742.weights by decide +kernel]
        exact R2742.endpoints_ok) (sorted_of_strict _ R2742.strict)

theorem row2743 : RowHistogram (V2K14MovingAffine21.part6[7]) := by
  let r := V2K14MovingAffine21.part6[7]
  let s := (LargeSpectra.data100.complete LargeSpectra.valid100 LargeSpectra.unique100)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2743.groups R2743.strict
  · rw [show r.sourceIndex = 2787 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2743.tape R2743.word (canonical_masks LargeSpectra.data100 LargeSpectra.valid100 LargeSpectra.unique100 LargeSpectra.Tape100.bits LargeSpectra.Tape100.valid) R2743.groups
      R2743.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2743.weights by decide +kernel]
        exact R2743.endpoints_ok) (sorted_of_strict _ R2743.strict)

theorem V2K14GroupRows342_covered : ∀ r ∈ V2K14MovingAffine21.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2736
  · exact row2737
  · exact row2738
  · exact row2739
  · exact row2740
  · exact row2741
  · exact row2742
  · exact row2743

end DistinctCycleLengths.V2K14Moving.GroupChecks
