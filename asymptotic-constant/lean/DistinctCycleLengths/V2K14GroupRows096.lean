module
public import DistinctCycleLengths.V2K14MovingAffine06
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0768
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0769
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0770
public import DistinctCycleLengths.V2K14Shape15
public import DistinctCycleLengths.V2K14GroupEvidence0771
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence0772
public import DistinctCycleLengths.V2K14GroupEvidence0773
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0774
public import DistinctCycleLengths.V2K14GroupEvidence0775
public import DistinctCycleLengths.V2K14Shape01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row768 : RowHistogram (V2K14MovingAffine06.part0[0]) := by
  let r := V2K14MovingAffine06.part0[0]
  let s := Spectra.shape2
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R768.groups R768.strict
  · rw [show r.sourceIndex = 799 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R768.tape R768.word (explicit_masks _) R768.groups
      R768.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R768.weights by decide +kernel]
        exact R768.endpoints_ok) (sorted_of_strict _ R768.strict)

theorem row769 : RowHistogram (V2K14MovingAffine06.part0[1]) := by
  let r := V2K14MovingAffine06.part0[1]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R769.groups R769.strict
  · rw [show r.sourceIndex = 800 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R769.tape R769.word (explicit_masks _) R769.groups
      R769.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R769.weights by decide +kernel]
        exact R769.endpoints_ok) (sorted_of_strict _ R769.strict)

theorem row770 : RowHistogram (V2K14MovingAffine06.part0[2]) := by
  let r := V2K14MovingAffine06.part0[2]
  let s := Spectra.shape62
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R770.groups R770.strict
  · rw [show r.sourceIndex = 801 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R770.tape R770.word (explicit_masks _) R770.groups
      R770.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R770.weights by decide +kernel]
        exact R770.endpoints_ok) (sorted_of_strict _ R770.strict)

theorem row771 : RowHistogram (V2K14MovingAffine06.part0[3]) := by
  let r := V2K14MovingAffine06.part0[3]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R771.groups R771.strict
  · rw [show r.sourceIndex = 802 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R771.tape R771.word (explicit_masks _) R771.groups
      R771.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R771.weights by decide +kernel]
        exact R771.endpoints_ok) (sorted_of_strict _ R771.strict)

theorem row772 : RowHistogram (V2K14MovingAffine06.part0[4]) := by
  let r := V2K14MovingAffine06.part0[4]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R772.groups R772.strict
  · rw [show r.sourceIndex = 803 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R772.tape R772.word (explicit_masks _) R772.groups
      R772.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R772.weights by decide +kernel]
        exact R772.endpoints_ok) (sorted_of_strict _ R772.strict)

theorem row773 : RowHistogram (V2K14MovingAffine06.part0[5]) := by
  let r := V2K14MovingAffine06.part0[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R773.groups R773.strict
  · rw [show r.sourceIndex = 804 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R773.tape R773.word (explicit_masks _) R773.groups
      R773.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R773.weights by decide +kernel]
        exact R773.endpoints_ok) (sorted_of_strict _ R773.strict)

theorem row774 : RowHistogram (V2K14MovingAffine06.part0[6]) := by
  let r := V2K14MovingAffine06.part0[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R774.groups R774.strict
  · rw [show r.sourceIndex = 805 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R774.tape R774.word (explicit_masks _) R774.groups
      R774.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R774.weights by decide +kernel]
        exact R774.endpoints_ok) (sorted_of_strict _ R774.strict)

theorem row775 : RowHistogram (V2K14MovingAffine06.part0[7]) := by
  let r := V2K14MovingAffine06.part0[7]
  let s := Spectra.shape6
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R775.groups R775.strict
  · rw [show r.sourceIndex = 806 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R775.tape R775.word (explicit_masks _) R775.groups
      R775.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R775.weights by decide +kernel]
        exact R775.endpoints_ok) (sorted_of_strict _ R775.strict)

theorem V2K14GroupRows096_covered : ∀ r ∈ V2K14MovingAffine06.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row768
  · exact row769
  · exact row770
  · exact row771
  · exact row772
  · exact row773
  · exact row774
  · exact row775

end DistinctCycleLengths.V2K14Moving.GroupChecks
