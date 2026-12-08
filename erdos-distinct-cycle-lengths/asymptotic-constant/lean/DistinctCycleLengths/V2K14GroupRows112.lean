module
public import DistinctCycleLengths.V2K14MovingAffine07
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0896
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0897
public import DistinctCycleLengths.V2K14GroupEvidence0898
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0899
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0900
public import DistinctCycleLengths.V2K14GroupEvidence0901
public import DistinctCycleLengths.V2K14GroupEvidence0902
public import DistinctCycleLengths.V2K14GroupEvidence0903

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row896 : RowHistogram (V2K14MovingAffine07.part0[0]) := by
  let r := V2K14MovingAffine07.part0[0]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R896.groups R896.strict
  · rw [show r.sourceIndex = 927 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R896.tape R896.word (explicit_masks _) R896.groups
      R896.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R896.weights by decide +kernel]
        exact R896.endpoints_ok) (sorted_of_strict _ R896.strict)

theorem row897 : RowHistogram (V2K14MovingAffine07.part0[1]) := by
  let r := V2K14MovingAffine07.part0[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R897.groups R897.strict
  · rw [show r.sourceIndex = 928 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R897.tape R897.word (explicit_masks _) R897.groups
      R897.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R897.weights by decide +kernel]
        exact R897.endpoints_ok) (sorted_of_strict _ R897.strict)

theorem row898 : RowHistogram (V2K14MovingAffine07.part0[2]) := by
  let r := V2K14MovingAffine07.part0[2]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R898.groups R898.strict
  · rw [show r.sourceIndex = 929 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R898.tape R898.word (explicit_masks _) R898.groups
      R898.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R898.weights by decide +kernel]
        exact R898.endpoints_ok) (sorted_of_strict _ R898.strict)

theorem row899 : RowHistogram (V2K14MovingAffine07.part0[3]) := by
  let r := V2K14MovingAffine07.part0[3]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R899.groups R899.strict
  · rw [show r.sourceIndex = 930 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R899.tape R899.word (explicit_masks _) R899.groups
      R899.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R899.weights by decide +kernel]
        exact R899.endpoints_ok) (sorted_of_strict _ R899.strict)

theorem row900 : RowHistogram (V2K14MovingAffine07.part0[4]) := by
  let r := V2K14MovingAffine07.part0[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R900.groups R900.strict
  · rw [show r.sourceIndex = 931 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R900.tape R900.word (explicit_masks _) R900.groups
      R900.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R900.weights by decide +kernel]
        exact R900.endpoints_ok) (sorted_of_strict _ R900.strict)

theorem row901 : RowHistogram (V2K14MovingAffine07.part0[5]) := by
  let r := V2K14MovingAffine07.part0[5]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R901.groups R901.strict
  · rw [show r.sourceIndex = 932 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R901.tape R901.word (explicit_masks _) R901.groups
      R901.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R901.weights by decide +kernel]
        exact R901.endpoints_ok) (sorted_of_strict _ R901.strict)

theorem row902 : RowHistogram (V2K14MovingAffine07.part0[6]) := by
  let r := V2K14MovingAffine07.part0[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R902.groups R902.strict
  · rw [show r.sourceIndex = 933 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R902.tape R902.word (explicit_masks _) R902.groups
      R902.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R902.weights by decide +kernel]
        exact R902.endpoints_ok) (sorted_of_strict _ R902.strict)

theorem row903 : RowHistogram (V2K14MovingAffine07.part0[7]) := by
  let r := V2K14MovingAffine07.part0[7]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R903.groups R903.strict
  · rw [show r.sourceIndex = 934 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R903.tape R903.word (explicit_masks _) R903.groups
      R903.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R903.weights by decide +kernel]
        exact R903.endpoints_ok) (sorted_of_strict _ R903.strict)

theorem V2K14GroupRows112_covered : ∀ r ∈ V2K14MovingAffine07.part0, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row896
  · exact row897
  · exact row898
  · exact row899
  · exact row900
  · exact row901
  · exact row902
  · exact row903

end DistinctCycleLengths.V2K14Moving.GroupChecks
