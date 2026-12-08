module
public import DistinctCycleLengths.V2K14MovingAffine03
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0480
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence0481
public import DistinctCycleLengths.V2K14GroupEvidence0482
public import DistinctCycleLengths.V2K14GroupEvidence0483
public import DistinctCycleLengths.V2K14GroupEvidence0484
public import DistinctCycleLengths.V2K14GroupEvidence0485
public import DistinctCycleLengths.V2K14GroupEvidence0486
public import DistinctCycleLengths.V2K14GroupEvidence0487

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row480 : RowHistogram (V2K14MovingAffine03.part12[0]) := by
  let r := V2K14MovingAffine03.part12[0]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R480.groups R480.strict
  · rw [show r.sourceIndex = 511 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R480.tape R480.word (explicit_masks _) R480.groups
      R480.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R480.weights by decide +kernel]
        exact R480.endpoints_ok) (sorted_of_strict _ R480.strict)

theorem row481 : RowHistogram (V2K14MovingAffine03.part12[1]) := by
  let r := V2K14MovingAffine03.part12[1]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R481.groups R481.strict
  · rw [show r.sourceIndex = 512 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R481.tape R481.word (explicit_masks _) R481.groups
      R481.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R481.weights by decide +kernel]
        exact R481.endpoints_ok) (sorted_of_strict _ R481.strict)

theorem row482 : RowHistogram (V2K14MovingAffine03.part12[2]) := by
  let r := V2K14MovingAffine03.part12[2]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R482.groups R482.strict
  · rw [show r.sourceIndex = 513 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R482.tape R482.word (explicit_masks _) R482.groups
      R482.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R482.weights by decide +kernel]
        exact R482.endpoints_ok) (sorted_of_strict _ R482.strict)

theorem row483 : RowHistogram (V2K14MovingAffine03.part12[3]) := by
  let r := V2K14MovingAffine03.part12[3]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R483.groups R483.strict
  · rw [show r.sourceIndex = 514 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R483.tape R483.word (explicit_masks _) R483.groups
      R483.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R483.weights by decide +kernel]
        exact R483.endpoints_ok) (sorted_of_strict _ R483.strict)

theorem row484 : RowHistogram (V2K14MovingAffine03.part12[4]) := by
  let r := V2K14MovingAffine03.part12[4]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R484.groups R484.strict
  · rw [show r.sourceIndex = 515 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R484.tape R484.word (explicit_masks _) R484.groups
      R484.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R484.weights by decide +kernel]
        exact R484.endpoints_ok) (sorted_of_strict _ R484.strict)

theorem row485 : RowHistogram (V2K14MovingAffine03.part12[5]) := by
  let r := V2K14MovingAffine03.part12[5]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R485.groups R485.strict
  · rw [show r.sourceIndex = 516 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R485.tape R485.word (explicit_masks _) R485.groups
      R485.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R485.weights by decide +kernel]
        exact R485.endpoints_ok) (sorted_of_strict _ R485.strict)

theorem row486 : RowHistogram (V2K14MovingAffine03.part12[6]) := by
  let r := V2K14MovingAffine03.part12[6]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R486.groups R486.strict
  · rw [show r.sourceIndex = 517 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R486.tape R486.word (explicit_masks _) R486.groups
      R486.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R486.weights by decide +kernel]
        exact R486.endpoints_ok) (sorted_of_strict _ R486.strict)

theorem row487 : RowHistogram (V2K14MovingAffine03.part12[7]) := by
  let r := V2K14MovingAffine03.part12[7]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R487.groups R487.strict
  · rw [show r.sourceIndex = 518 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R487.tape R487.word (explicit_masks _) R487.groups
      R487.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R487.weights by decide +kernel]
        exact R487.endpoints_ok) (sorted_of_strict _ R487.strict)

theorem V2K14GroupRows060_covered : ∀ r ∈ V2K14MovingAffine03.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row480
  · exact row481
  · exact row482
  · exact row483
  · exact row484
  · exact row485
  · exact row486
  · exact row487

end DistinctCycleLengths.V2K14Moving.GroupChecks
