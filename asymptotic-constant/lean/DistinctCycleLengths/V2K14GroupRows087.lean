module
public import DistinctCycleLengths.V2K14MovingAffine05
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0696
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence0697
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0698
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence0699
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0700
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0701
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0702
public import DistinctCycleLengths.V2K14Shape15
public import DistinctCycleLengths.V2K14GroupEvidence0703

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row696 : RowHistogram (V2K14MovingAffine05.part7[0]) := by
  let r := V2K14MovingAffine05.part7[0]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R696.groups R696.strict
  · rw [show r.sourceIndex = 727 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R696.tape R696.word (explicit_masks _) R696.groups
      R696.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R696.weights by decide +kernel]
        exact R696.endpoints_ok) (sorted_of_strict _ R696.strict)

theorem row697 : RowHistogram (V2K14MovingAffine05.part7[1]) := by
  let r := V2K14MovingAffine05.part7[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R697.groups R697.strict
  · rw [show r.sourceIndex = 728 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R697.tape R697.word (explicit_masks _) R697.groups
      R697.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R697.weights by decide +kernel]
        exact R697.endpoints_ok) (sorted_of_strict _ R697.strict)

theorem row698 : RowHistogram (V2K14MovingAffine05.part7[2]) := by
  let r := V2K14MovingAffine05.part7[2]
  let s := Spectra.shape16
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R698.groups R698.strict
  · rw [show r.sourceIndex = 729 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R698.tape R698.word (explicit_masks _) R698.groups
      R698.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R698.weights by decide +kernel]
        exact R698.endpoints_ok) (sorted_of_strict _ R698.strict)

theorem row699 : RowHistogram (V2K14MovingAffine05.part7[3]) := by
  let r := V2K14MovingAffine05.part7[3]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R699.groups R699.strict
  · rw [show r.sourceIndex = 730 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R699.tape R699.word (explicit_masks _) R699.groups
      R699.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R699.weights by decide +kernel]
        exact R699.endpoints_ok) (sorted_of_strict _ R699.strict)

theorem row700 : RowHistogram (V2K14MovingAffine05.part7[4]) := by
  let r := V2K14MovingAffine05.part7[4]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R700.groups R700.strict
  · rw [show r.sourceIndex = 731 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R700.tape R700.word (explicit_masks _) R700.groups
      R700.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R700.weights by decide +kernel]
        exact R700.endpoints_ok) (sorted_of_strict _ R700.strict)

theorem row701 : RowHistogram (V2K14MovingAffine05.part7[5]) := by
  let r := V2K14MovingAffine05.part7[5]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R701.groups R701.strict
  · rw [show r.sourceIndex = 732 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R701.tape R701.word (explicit_masks _) R701.groups
      R701.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R701.weights by decide +kernel]
        exact R701.endpoints_ok) (sorted_of_strict _ R701.strict)

theorem row702 : RowHistogram (V2K14MovingAffine05.part7[6]) := by
  let r := V2K14MovingAffine05.part7[6]
  let s := Spectra.shape60
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R702.groups R702.strict
  · rw [show r.sourceIndex = 733 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R702.tape R702.word (explicit_masks _) R702.groups
      R702.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R702.weights by decide +kernel]
        exact R702.endpoints_ok) (sorted_of_strict _ R702.strict)

theorem row703 : RowHistogram (V2K14MovingAffine05.part7[7]) := by
  let r := V2K14MovingAffine05.part7[7]
  let s := Spectra.shape60
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R703.groups R703.strict
  · rw [show r.sourceIndex = 734 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R703.tape R703.word (explicit_masks _) R703.groups
      R703.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R703.weights by decide +kernel]
        exact R703.endpoints_ok) (sorted_of_strict _ R703.strict)

theorem V2K14GroupRows087_covered : ∀ r ∈ V2K14MovingAffine05.part7, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row696
  · exact row697
  · exact row698
  · exact row699
  · exact row700
  · exact row701
  · exact row702
  · exact row703

end DistinctCycleLengths.V2K14Moving.GroupChecks
