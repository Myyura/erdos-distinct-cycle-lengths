module
public import DistinctCycleLengths.V2K14MovingAffine07
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0944
public import DistinctCycleLengths.V2K14Shape35
public import DistinctCycleLengths.V2K14GroupEvidence0945
public import DistinctCycleLengths.V2K14Shape16
public import DistinctCycleLengths.V2K14GroupEvidence0946
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence0947
public import DistinctCycleLengths.V2K14GroupEvidence0948
public import DistinctCycleLengths.V2K14Shape37
public import DistinctCycleLengths.V2K14GroupEvidence0949
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence0950
public import DistinctCycleLengths.V2K14Shape38
public import DistinctCycleLengths.V2K14GroupEvidence0951

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row944 : RowHistogram (V2K14MovingAffine07.part6[0]) := by
  let r := V2K14MovingAffine07.part6[0]
  let s := Spectra.shape143
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R944.groups R944.strict
  · rw [show r.sourceIndex = 975 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R944.tape R944.word (explicit_masks _) R944.groups
      R944.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R944.weights by decide +kernel]
        exact R944.endpoints_ok) (sorted_of_strict _ R944.strict)

theorem row945 : RowHistogram (V2K14MovingAffine07.part6[1]) := by
  let r := V2K14MovingAffine07.part6[1]
  let s := Spectra.shape67
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R945.groups R945.strict
  · rw [show r.sourceIndex = 976 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R945.tape R945.word (explicit_masks _) R945.groups
      R945.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R945.weights by decide +kernel]
        exact R945.endpoints_ok) (sorted_of_strict _ R945.strict)

theorem row946 : RowHistogram (V2K14MovingAffine07.part6[2]) := by
  let r := V2K14MovingAffine07.part6[2]
  let s := Spectra.shape99
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R946.groups R946.strict
  · rw [show r.sourceIndex = 977 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R946.tape R946.word (explicit_masks _) R946.groups
      R946.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R946.weights by decide +kernel]
        exact R946.endpoints_ok) (sorted_of_strict _ R946.strict)

theorem row947 : RowHistogram (V2K14MovingAffine07.part6[3]) := by
  let r := V2K14MovingAffine07.part6[3]
  let s := Spectra.shape98
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R947.groups R947.strict
  · rw [show r.sourceIndex = 978 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R947.tape R947.word (explicit_masks _) R947.groups
      R947.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R947.weights by decide +kernel]
        exact R947.endpoints_ok) (sorted_of_strict _ R947.strict)

theorem row948 : RowHistogram (V2K14MovingAffine07.part6[4]) := by
  let r := V2K14MovingAffine07.part6[4]
  let s := Spectra.shape148
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R948.groups R948.strict
  · rw [show r.sourceIndex = 979 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R948.tape R948.word (explicit_masks _) R948.groups
      R948.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R948.weights by decide +kernel]
        exact R948.endpoints_ok) (sorted_of_strict _ R948.strict)

theorem row949 : RowHistogram (V2K14MovingAffine07.part6[5]) := by
  let r := V2K14MovingAffine07.part6[5]
  let s := Spectra.shape132
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R949.groups R949.strict
  · rw [show r.sourceIndex = 980 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R949.tape R949.word (explicit_masks _) R949.groups
      R949.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R949.weights by decide +kernel]
        exact R949.endpoints_ok) (sorted_of_strict _ R949.strict)

theorem row950 : RowHistogram (V2K14MovingAffine07.part6[6]) := by
  let r := V2K14MovingAffine07.part6[6]
  let s := Spectra.shape155
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R950.groups R950.strict
  · rw [show r.sourceIndex = 981 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R950.tape R950.word (explicit_masks _) R950.groups
      R950.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R950.weights by decide +kernel]
        exact R950.endpoints_ok) (sorted_of_strict _ R950.strict)

theorem row951 : RowHistogram (V2K14MovingAffine07.part6[7]) := by
  let r := V2K14MovingAffine07.part6[7]
  let s := Spectra.shape155
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R951.groups R951.strict
  · rw [show r.sourceIndex = 982 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R951.tape R951.word (explicit_masks _) R951.groups
      R951.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R951.weights by decide +kernel]
        exact R951.endpoints_ok) (sorted_of_strict _ R951.strict)

theorem V2K14GroupRows118_covered : ∀ r ∈ V2K14MovingAffine07.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row944
  · exact row945
  · exact row946
  · exact row947
  · exact row948
  · exact row949
  · exact row950
  · exact row951

end DistinctCycleLengths.V2K14Moving.GroupChecks
