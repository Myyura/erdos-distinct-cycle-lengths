module
public import DistinctCycleLengths.V2K14MovingAffine04
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0520
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0521
public import DistinctCycleLengths.V2K14GroupEvidence0522
public import DistinctCycleLengths.V2K14GroupEvidence0523
public import DistinctCycleLengths.V2K14GroupEvidence0524
public import DistinctCycleLengths.V2K14GroupEvidence0525
public import DistinctCycleLengths.V2K14GroupEvidence0526
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0527
public import DistinctCycleLengths.V2K14Shape24

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row520 : RowHistogram (V2K14MovingAffine04.part1[0]) := by
  let r := V2K14MovingAffine04.part1[0]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R520.groups R520.strict
  · rw [show r.sourceIndex = 551 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R520.tape R520.word (explicit_masks _) R520.groups
      R520.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R520.weights by decide +kernel]
        exact R520.endpoints_ok) (sorted_of_strict _ R520.strict)

theorem row521 : RowHistogram (V2K14MovingAffine04.part1[1]) := by
  let r := V2K14MovingAffine04.part1[1]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R521.groups R521.strict
  · rw [show r.sourceIndex = 552 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R521.tape R521.word (explicit_masks _) R521.groups
      R521.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R521.weights by decide +kernel]
        exact R521.endpoints_ok) (sorted_of_strict _ R521.strict)

theorem row522 : RowHistogram (V2K14MovingAffine04.part1[2]) := by
  let r := V2K14MovingAffine04.part1[2]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R522.groups R522.strict
  · rw [show r.sourceIndex = 553 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R522.tape R522.word (explicit_masks _) R522.groups
      R522.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R522.weights by decide +kernel]
        exact R522.endpoints_ok) (sorted_of_strict _ R522.strict)

theorem row523 : RowHistogram (V2K14MovingAffine04.part1[3]) := by
  let r := V2K14MovingAffine04.part1[3]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R523.groups R523.strict
  · rw [show r.sourceIndex = 554 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R523.tape R523.word (explicit_masks _) R523.groups
      R523.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R523.weights by decide +kernel]
        exact R523.endpoints_ok) (sorted_of_strict _ R523.strict)

theorem row524 : RowHistogram (V2K14MovingAffine04.part1[4]) := by
  let r := V2K14MovingAffine04.part1[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R524.groups R524.strict
  · rw [show r.sourceIndex = 555 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R524.tape R524.word (explicit_masks _) R524.groups
      R524.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R524.weights by decide +kernel]
        exact R524.endpoints_ok) (sorted_of_strict _ R524.strict)

theorem row525 : RowHistogram (V2K14MovingAffine04.part1[5]) := by
  let r := V2K14MovingAffine04.part1[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R525.groups R525.strict
  · rw [show r.sourceIndex = 556 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R525.tape R525.word (explicit_masks _) R525.groups
      R525.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R525.weights by decide +kernel]
        exact R525.endpoints_ok) (sorted_of_strict _ R525.strict)

theorem row526 : RowHistogram (V2K14MovingAffine04.part1[6]) := by
  let r := V2K14MovingAffine04.part1[6]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R526.groups R526.strict
  · rw [show r.sourceIndex = 557 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R526.tape R526.word (explicit_masks _) R526.groups
      R526.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R526.weights by decide +kernel]
        exact R526.endpoints_ok) (sorted_of_strict _ R526.strict)

theorem row527 : RowHistogram (V2K14MovingAffine04.part1[7]) := by
  let r := V2K14MovingAffine04.part1[7]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R527.groups R527.strict
  · rw [show r.sourceIndex = 558 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R527.tape R527.word (explicit_masks _) R527.groups
      R527.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R527.weights by decide +kernel]
        exact R527.endpoints_ok) (sorted_of_strict _ R527.strict)

theorem V2K14GroupRows065_covered : ∀ r ∈ V2K14MovingAffine04.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row520
  · exact row521
  · exact row522
  · exact row523
  · exact row524
  · exact row525
  · exact row526
  · exact row527

end DistinctCycleLengths.V2K14Moving.GroupChecks
