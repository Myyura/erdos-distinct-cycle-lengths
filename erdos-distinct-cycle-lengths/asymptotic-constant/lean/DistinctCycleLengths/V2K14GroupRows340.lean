module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2720
public import DistinctCycleLengths.V2K14MidShape115
public import DistinctCycleLengths.V2K14GroupEvidence2721
public import DistinctCycleLengths.V2K14MidShape131
public import DistinctCycleLengths.V2K14GroupEvidence2722
public import DistinctCycleLengths.V2K14LargeTape062
public import DistinctCycleLengths.V2K14GroupEvidence2723
public import DistinctCycleLengths.V2K14LargeTape327
public import DistinctCycleLengths.V2K14GroupEvidence2724
public import DistinctCycleLengths.V2K14MidShape081
public import DistinctCycleLengths.V2K14GroupEvidence2725
public import DistinctCycleLengths.V2K14LargeTape082
public import DistinctCycleLengths.V2K14GroupEvidence2726
public import DistinctCycleLengths.V2K14MidShape107
public import DistinctCycleLengths.V2K14GroupEvidence2727
public import DistinctCycleLengths.V2K14LargeTape169

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2720 : RowHistogram (V2K14MovingAffine21.part4[0]) := by
  let r := V2K14MovingAffine21.part4[0]
  let s := MidSpectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2720.groups R2720.strict
  · rw [show r.sourceIndex = 2764 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2720.tape R2720.word (explicit_masks _) R2720.groups
      R2720.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2720.weights by decide +kernel]
        exact R2720.endpoints_ok) (sorted_of_strict _ R2720.strict)

theorem row2721 : RowHistogram (V2K14MovingAffine21.part4[1]) := by
  let r := V2K14MovingAffine21.part4[1]
  let s := MidSpectra.shape131
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2721.groups R2721.strict
  · rw [show r.sourceIndex = 2765 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2721.tape R2721.word (explicit_masks _) R2721.groups
      R2721.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2721.weights by decide +kernel]
        exact R2721.endpoints_ok) (sorted_of_strict _ R2721.strict)

theorem row2722 : RowHistogram (V2K14MovingAffine21.part4[2]) := by
  let r := V2K14MovingAffine21.part4[2]
  let s := (LargeSpectra.data62.complete LargeSpectra.valid62 LargeSpectra.unique62)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2722.groups R2722.strict
  · rw [show r.sourceIndex = 2766 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2722.tape R2722.word (canonical_masks LargeSpectra.data62 LargeSpectra.valid62 LargeSpectra.unique62 LargeSpectra.Tape062.bits LargeSpectra.Tape062.valid) R2722.groups
      R2722.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2722.weights by decide +kernel]
        exact R2722.endpoints_ok) (sorted_of_strict _ R2722.strict)

theorem row2723 : RowHistogram (V2K14MovingAffine21.part4[3]) := by
  let r := V2K14MovingAffine21.part4[3]
  let s := (LargeSpectra.data327.complete LargeSpectra.valid327 LargeSpectra.unique327)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2723.groups R2723.strict
  · rw [show r.sourceIndex = 2767 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2723.tape R2723.word (canonical_masks LargeSpectra.data327 LargeSpectra.valid327 LargeSpectra.unique327 LargeSpectra.Tape327.bits LargeSpectra.Tape327.valid) R2723.groups
      R2723.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2723.weights by decide +kernel]
        exact R2723.endpoints_ok) (sorted_of_strict _ R2723.strict)

theorem row2724 : RowHistogram (V2K14MovingAffine21.part4[4]) := by
  let r := V2K14MovingAffine21.part4[4]
  let s := MidSpectra.shape81
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2724.groups R2724.strict
  · rw [show r.sourceIndex = 2768 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2724.tape R2724.word (explicit_masks _) R2724.groups
      R2724.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2724.weights by decide +kernel]
        exact R2724.endpoints_ok) (sorted_of_strict _ R2724.strict)

theorem row2725 : RowHistogram (V2K14MovingAffine21.part4[5]) := by
  let r := V2K14MovingAffine21.part4[5]
  let s := (LargeSpectra.data82.complete LargeSpectra.valid82 LargeSpectra.unique82)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2725.groups R2725.strict
  · rw [show r.sourceIndex = 2769 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2725.tape R2725.word (canonical_masks LargeSpectra.data82 LargeSpectra.valid82 LargeSpectra.unique82 LargeSpectra.Tape082.bits LargeSpectra.Tape082.valid) R2725.groups
      R2725.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2725.weights by decide +kernel]
        exact R2725.endpoints_ok) (sorted_of_strict _ R2725.strict)

theorem row2726 : RowHistogram (V2K14MovingAffine21.part4[6]) := by
  let r := V2K14MovingAffine21.part4[6]
  let s := MidSpectra.shape107
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2726.groups R2726.strict
  · rw [show r.sourceIndex = 2770 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2726.tape R2726.word (explicit_masks _) R2726.groups
      R2726.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2726.weights by decide +kernel]
        exact R2726.endpoints_ok) (sorted_of_strict _ R2726.strict)

theorem row2727 : RowHistogram (V2K14MovingAffine21.part4[7]) := by
  let r := V2K14MovingAffine21.part4[7]
  let s := (LargeSpectra.data169.complete LargeSpectra.valid169 LargeSpectra.unique169)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2727.groups R2727.strict
  · rw [show r.sourceIndex = 2771 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2727.tape R2727.word (canonical_masks LargeSpectra.data169 LargeSpectra.valid169 LargeSpectra.unique169 LargeSpectra.Tape169.bits LargeSpectra.Tape169.valid) R2727.groups
      R2727.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2727.weights by decide +kernel]
        exact R2727.endpoints_ok) (sorted_of_strict _ R2727.strict)

theorem V2K14GroupRows340_covered : ∀ r ∈ V2K14MovingAffine21.part4, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2720
  · exact row2721
  · exact row2722
  · exact row2723
  · exact row2724
  · exact row2725
  · exact row2726
  · exact row2727

end DistinctCycleLengths.V2K14Moving.GroupChecks
