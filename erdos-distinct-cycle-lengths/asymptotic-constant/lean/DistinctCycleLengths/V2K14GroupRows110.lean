module
public import DistinctCycleLengths.V2K14MovingAffine06
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0880
public import DistinctCycleLengths.V2K14Shape21
public import DistinctCycleLengths.V2K14GroupEvidence0881
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0882
public import DistinctCycleLengths.V2K14Shape13
public import DistinctCycleLengths.V2K14GroupEvidence0883
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0884
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence0885
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence0886
public import DistinctCycleLengths.V2K14GroupEvidence0887

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row880 : RowHistogram (V2K14MovingAffine06.part14[0]) := by
  let r := V2K14MovingAffine06.part14[0]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R880.groups R880.strict
  · rw [show r.sourceIndex = 911 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R880.tape R880.word (explicit_masks _) R880.groups
      R880.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R880.weights by decide +kernel]
        exact R880.endpoints_ok) (sorted_of_strict _ R880.strict)

theorem row881 : RowHistogram (V2K14MovingAffine06.part14[1]) := by
  let r := V2K14MovingAffine06.part14[1]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R881.groups R881.strict
  · rw [show r.sourceIndex = 912 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R881.tape R881.word (explicit_masks _) R881.groups
      R881.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R881.weights by decide +kernel]
        exact R881.endpoints_ok) (sorted_of_strict _ R881.strict)

theorem row882 : RowHistogram (V2K14MovingAffine06.part14[2]) := by
  let r := V2K14MovingAffine06.part14[2]
  let s := Spectra.shape52
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R882.groups R882.strict
  · rw [show r.sourceIndex = 913 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R882.tape R882.word (explicit_masks _) R882.groups
      R882.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R882.weights by decide +kernel]
        exact R882.endpoints_ok) (sorted_of_strict _ R882.strict)

theorem row883 : RowHistogram (V2K14MovingAffine06.part14[3]) := by
  let r := V2K14MovingAffine06.part14[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R883.groups R883.strict
  · rw [show r.sourceIndex = 914 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R883.tape R883.word (explicit_masks _) R883.groups
      R883.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R883.weights by decide +kernel]
        exact R883.endpoints_ok) (sorted_of_strict _ R883.strict)

theorem row884 : RowHistogram (V2K14MovingAffine06.part14[4]) := by
  let r := V2K14MovingAffine06.part14[4]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R884.groups R884.strict
  · rw [show r.sourceIndex = 915 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R884.tape R884.word (explicit_masks _) R884.groups
      R884.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R884.weights by decide +kernel]
        exact R884.endpoints_ok) (sorted_of_strict _ R884.strict)

theorem row885 : RowHistogram (V2K14MovingAffine06.part14[5]) := by
  let r := V2K14MovingAffine06.part14[5]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R885.groups R885.strict
  · rw [show r.sourceIndex = 916 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R885.tape R885.word (explicit_masks _) R885.groups
      R885.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R885.weights by decide +kernel]
        exact R885.endpoints_ok) (sorted_of_strict _ R885.strict)

theorem row886 : RowHistogram (V2K14MovingAffine06.part14[6]) := by
  let r := V2K14MovingAffine06.part14[6]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R886.groups R886.strict
  · rw [show r.sourceIndex = 917 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R886.tape R886.word (explicit_masks _) R886.groups
      R886.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R886.weights by decide +kernel]
        exact R886.endpoints_ok) (sorted_of_strict _ R886.strict)

theorem row887 : RowHistogram (V2K14MovingAffine06.part14[7]) := by
  let r := V2K14MovingAffine06.part14[7]
  let s := Spectra.shape97
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R887.groups R887.strict
  · rw [show r.sourceIndex = 918 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R887.tape R887.word (explicit_masks _) R887.groups
      R887.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R887.weights by decide +kernel]
        exact R887.endpoints_ok) (sorted_of_strict _ R887.strict)

theorem V2K14GroupRows110_covered : ∀ r ∈ V2K14MovingAffine06.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row880
  · exact row881
  · exact row882
  · exact row883
  · exact row884
  · exact row885
  · exact row886
  · exact row887

end DistinctCycleLengths.V2K14Moving.GroupChecks
