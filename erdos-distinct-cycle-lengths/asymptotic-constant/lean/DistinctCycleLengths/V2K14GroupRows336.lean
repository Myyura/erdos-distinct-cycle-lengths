module
public import DistinctCycleLengths.V2K14MovingAffine21
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2688
public import DistinctCycleLengths.V2K14LargeTape366
public import DistinctCycleLengths.V2K14GroupEvidence2689
public import DistinctCycleLengths.V2K14LargeTape094
public import DistinctCycleLengths.V2K14GroupEvidence2690
public import DistinctCycleLengths.V2K14LargeTape093
public import DistinctCycleLengths.V2K14GroupEvidence2691
public import DistinctCycleLengths.V2K14LargeTape380
public import DistinctCycleLengths.V2K14GroupEvidence2692
public import DistinctCycleLengths.V2K14MidShape113
public import DistinctCycleLengths.V2K14GroupEvidence2693
public import DistinctCycleLengths.V2K14LargeTape335
public import DistinctCycleLengths.V2K14GroupEvidence2694
public import DistinctCycleLengths.V2K14LargeTape211
public import DistinctCycleLengths.V2K14GroupEvidence2695
public import DistinctCycleLengths.V2K14MidShape111

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2688 : RowHistogram (V2K14MovingAffine21.part0[0]) := by
  let r := V2K14MovingAffine21.part0[0]
  let s := (LargeSpectra.data366.complete LargeSpectra.valid366 LargeSpectra.unique366)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2688.groups R2688.strict
  · rw [show r.sourceIndex = 2732 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 8192 R2688.tape R2688.word (canonical_masks LargeSpectra.data366 LargeSpectra.valid366 LargeSpectra.unique366 LargeSpectra.Tape366.bits LargeSpectra.Tape366.valid) R2688.groups
      R2688.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2688.weights by decide +kernel]
        exact R2688.endpoints_ok) (sorted_of_strict _ R2688.strict)

theorem row2689 : RowHistogram (V2K14MovingAffine21.part0[1]) := by
  let r := V2K14MovingAffine21.part0[1]
  let s := (LargeSpectra.data94.complete LargeSpectra.valid94 LargeSpectra.unique94)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2689.groups R2689.strict
  · rw [show r.sourceIndex = 2733 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2689.tape R2689.word (canonical_masks LargeSpectra.data94 LargeSpectra.valid94 LargeSpectra.unique94 LargeSpectra.Tape094.bits LargeSpectra.Tape094.valid) R2689.groups
      R2689.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2689.weights by decide +kernel]
        exact R2689.endpoints_ok) (sorted_of_strict _ R2689.strict)

theorem row2690 : RowHistogram (V2K14MovingAffine21.part0[2]) := by
  let r := V2K14MovingAffine21.part0[2]
  let s := (LargeSpectra.data93.complete LargeSpectra.valid93 LargeSpectra.unique93)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2690.groups R2690.strict
  · rw [show r.sourceIndex = 2734 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2690.tape R2690.word (canonical_masks LargeSpectra.data93 LargeSpectra.valid93 LargeSpectra.unique93 LargeSpectra.Tape093.bits LargeSpectra.Tape093.valid) R2690.groups
      R2690.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2690.weights by decide +kernel]
        exact R2690.endpoints_ok) (sorted_of_strict _ R2690.strict)

theorem row2691 : RowHistogram (V2K14MovingAffine21.part0[3]) := by
  let r := V2K14MovingAffine21.part0[3]
  let s := (LargeSpectra.data380.complete LargeSpectra.valid380 LargeSpectra.unique380)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2691.groups R2691.strict
  · rw [show r.sourceIndex = 2735 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 16384 R2691.tape R2691.word (canonical_masks LargeSpectra.data380 LargeSpectra.valid380 LargeSpectra.unique380 LargeSpectra.Tape380.bits LargeSpectra.Tape380.valid) R2691.groups
      R2691.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2691.weights by decide +kernel]
        exact R2691.endpoints_ok) (sorted_of_strict _ R2691.strict)

theorem row2692 : RowHistogram (V2K14MovingAffine21.part0[4]) := by
  let r := V2K14MovingAffine21.part0[4]
  let s := MidSpectra.shape113
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2692.groups R2692.strict
  · rw [show r.sourceIndex = 2736 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 178 R2692.tape R2692.word (explicit_masks _) R2692.groups
      R2692.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2692.weights by decide +kernel]
        exact R2692.endpoints_ok) (sorted_of_strict _ R2692.strict)

theorem row2693 : RowHistogram (V2K14MovingAffine21.part0[5]) := by
  let r := V2K14MovingAffine21.part0[5]
  let s := (LargeSpectra.data335.complete LargeSpectra.valid335 LargeSpectra.unique335)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2693.groups R2693.strict
  · rw [show r.sourceIndex = 2737 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2693.tape R2693.word (canonical_masks LargeSpectra.data335 LargeSpectra.valid335 LargeSpectra.unique335 LargeSpectra.Tape335.bits LargeSpectra.Tape335.valid) R2693.groups
      R2693.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2693.weights by decide +kernel]
        exact R2693.endpoints_ok) (sorted_of_strict _ R2693.strict)

theorem row2694 : RowHistogram (V2K14MovingAffine21.part0[6]) := by
  let r := V2K14MovingAffine21.part0[6]
  let s := (LargeSpectra.data211.complete LargeSpectra.valid211 LargeSpectra.unique211)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2694.groups R2694.strict
  · rw [show r.sourceIndex = 2738 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2694.tape R2694.word (canonical_masks LargeSpectra.data211 LargeSpectra.valid211 LargeSpectra.unique211 LargeSpectra.Tape211.bits LargeSpectra.Tape211.valid) R2694.groups
      R2694.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2694.weights by decide +kernel]
        exact R2694.endpoints_ok) (sorted_of_strict _ R2694.strict)

theorem row2695 : RowHistogram (V2K14MovingAffine21.part0[7]) := by
  let r := V2K14MovingAffine21.part0[7]
  let s := MidSpectra.shape111
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2695.groups R2695.strict
  · rw [show r.sourceIndex = 2739 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 180 R2695.tape R2695.word (explicit_masks _) R2695.groups
      R2695.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2695.weights by decide +kernel]
        exact R2695.endpoints_ok) (sorted_of_strict _ R2695.strict)

theorem V2K14GroupRows336_covered : ∀ r ∈ V2K14MovingAffine21.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2688
  · exact row2689
  · exact row2690
  · exact row2691
  · exact row2692
  · exact row2693
  · exact row2694
  · exact row2695

end DistinctCycleLengths.V2K14Moving.GroupChecks
