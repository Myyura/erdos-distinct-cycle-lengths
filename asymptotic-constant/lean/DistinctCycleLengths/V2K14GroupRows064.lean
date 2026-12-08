module
public import DistinctCycleLengths.V2K14MovingAffine04
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0512
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0513
public import DistinctCycleLengths.V2K14GroupEvidence0514
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence0515
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0516
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0517
public import DistinctCycleLengths.V2K14GroupEvidence0518
public import DistinctCycleLengths.V2K14GroupEvidence0519
public import DistinctCycleLengths.V2K14Shape31

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row512 : RowHistogram (V2K14MovingAffine04.part0[0]) := by
  let r := V2K14MovingAffine04.part0[0]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R512.groups R512.strict
  · rw [show r.sourceIndex = 543 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R512.tape R512.word (explicit_masks _) R512.groups
      R512.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R512.weights by decide +kernel]
        exact R512.endpoints_ok) (sorted_of_strict _ R512.strict)

theorem row513 : RowHistogram (V2K14MovingAffine04.part0[1]) := by
  let r := V2K14MovingAffine04.part0[1]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R513.groups R513.strict
  · rw [show r.sourceIndex = 544 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R513.tape R513.word (explicit_masks _) R513.groups
      R513.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R513.weights by decide +kernel]
        exact R513.endpoints_ok) (sorted_of_strict _ R513.strict)

theorem row514 : RowHistogram (V2K14MovingAffine04.part0[2]) := by
  let r := V2K14MovingAffine04.part0[2]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R514.groups R514.strict
  · rw [show r.sourceIndex = 545 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R514.tape R514.word (explicit_masks _) R514.groups
      R514.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R514.weights by decide +kernel]
        exact R514.endpoints_ok) (sorted_of_strict _ R514.strict)

theorem row515 : RowHistogram (V2K14MovingAffine04.part0[3]) := by
  let r := V2K14MovingAffine04.part0[3]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R515.groups R515.strict
  · rw [show r.sourceIndex = 546 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R515.tape R515.word (explicit_masks _) R515.groups
      R515.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R515.weights by decide +kernel]
        exact R515.endpoints_ok) (sorted_of_strict _ R515.strict)

theorem row516 : RowHistogram (V2K14MovingAffine04.part0[4]) := by
  let r := V2K14MovingAffine04.part0[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R516.groups R516.strict
  · rw [show r.sourceIndex = 547 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R516.tape R516.word (explicit_masks _) R516.groups
      R516.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R516.weights by decide +kernel]
        exact R516.endpoints_ok) (sorted_of_strict _ R516.strict)

theorem row517 : RowHistogram (V2K14MovingAffine04.part0[5]) := by
  let r := V2K14MovingAffine04.part0[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R517.groups R517.strict
  · rw [show r.sourceIndex = 548 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R517.tape R517.word (explicit_masks _) R517.groups
      R517.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R517.weights by decide +kernel]
        exact R517.endpoints_ok) (sorted_of_strict _ R517.strict)

theorem row518 : RowHistogram (V2K14MovingAffine04.part0[6]) := by
  let r := V2K14MovingAffine04.part0[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R518.groups R518.strict
  · rw [show r.sourceIndex = 549 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R518.tape R518.word (explicit_masks _) R518.groups
      R518.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R518.weights by decide +kernel]
        exact R518.endpoints_ok) (sorted_of_strict _ R518.strict)

theorem row519 : RowHistogram (V2K14MovingAffine04.part0[7]) := by
  let r := V2K14MovingAffine04.part0[7]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R519.groups R519.strict
  · rw [show r.sourceIndex = 550 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R519.tape R519.word (explicit_masks _) R519.groups
      R519.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R519.weights by decide +kernel]
        exact R519.endpoints_ok) (sorted_of_strict _ R519.strict)

theorem V2K14GroupRows064_covered : ∀ r ∈ V2K14MovingAffine04.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row512
  · exact row513
  · exact row514
  · exact row515
  · exact row516
  · exact row517
  · exact row518
  · exact row519

end DistinctCycleLengths.V2K14Moving.GroupChecks
