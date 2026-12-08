module
public import DistinctCycleLengths.V2K14MovingAffine00
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0112
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0113
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence0114
public import DistinctCycleLengths.V2K14Shape36
public import DistinctCycleLengths.V2K14GroupEvidence0115
public import DistinctCycleLengths.V2K14GroupEvidence0116
public import DistinctCycleLengths.V2K14GroupEvidence0117
public import DistinctCycleLengths.V2K14GroupEvidence0118
public import DistinctCycleLengths.V2K14GroupEvidence0119
public import DistinctCycleLengths.V2K14Shape21

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row112 : RowHistogram (V2K14MovingAffine00.part14[0]) := by
  let r := V2K14MovingAffine00.part14[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R112.groups R112.strict
  · rw [show r.sourceIndex = 143 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R112.tape R112.word (explicit_masks _) R112.groups
      R112.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R112.weights by decide +kernel]
        exact R112.endpoints_ok) (sorted_of_strict _ R112.strict)

theorem row113 : RowHistogram (V2K14MovingAffine00.part14[1]) := by
  let r := V2K14MovingAffine00.part14[1]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R113.groups R113.strict
  · rw [show r.sourceIndex = 144 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R113.tape R113.word (explicit_masks _) R113.groups
      R113.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R113.weights by decide +kernel]
        exact R113.endpoints_ok) (sorted_of_strict _ R113.strict)

theorem row114 : RowHistogram (V2K14MovingAffine00.part14[2]) := by
  let r := V2K14MovingAffine00.part14[2]
  let s := Spectra.shape144
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R114.groups R114.strict
  · rw [show r.sourceIndex = 145 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R114.tape R114.word (explicit_masks _) R114.groups
      R114.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R114.weights by decide +kernel]
        exact R114.endpoints_ok) (sorted_of_strict _ R114.strict)

theorem row115 : RowHistogram (V2K14MovingAffine00.part14[3]) := by
  let r := V2K14MovingAffine00.part14[3]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R115.groups R115.strict
  · rw [show r.sourceIndex = 146 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R115.tape R115.word (explicit_masks _) R115.groups
      R115.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R115.weights by decide +kernel]
        exact R115.endpoints_ok) (sorted_of_strict _ R115.strict)

theorem row116 : RowHistogram (V2K14MovingAffine00.part14[4]) := by
  let r := V2K14MovingAffine00.part14[4]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R116.groups R116.strict
  · rw [show r.sourceIndex = 147 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R116.tape R116.word (explicit_masks _) R116.groups
      R116.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R116.weights by decide +kernel]
        exact R116.endpoints_ok) (sorted_of_strict _ R116.strict)

theorem row117 : RowHistogram (V2K14MovingAffine00.part14[5]) := by
  let r := V2K14MovingAffine00.part14[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R117.groups R117.strict
  · rw [show r.sourceIndex = 148 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R117.tape R117.word (explicit_masks _) R117.groups
      R117.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R117.weights by decide +kernel]
        exact R117.endpoints_ok) (sorted_of_strict _ R117.strict)

theorem row118 : RowHistogram (V2K14MovingAffine00.part14[6]) := by
  let r := V2K14MovingAffine00.part14[6]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R118.groups R118.strict
  · rw [show r.sourceIndex = 149 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R118.tape R118.word (explicit_masks _) R118.groups
      R118.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R118.weights by decide +kernel]
        exact R118.endpoints_ok) (sorted_of_strict _ R118.strict)

theorem row119 : RowHistogram (V2K14MovingAffine00.part14[7]) := by
  let r := V2K14MovingAffine00.part14[7]
  let s := Spectra.shape86
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R119.groups R119.strict
  · rw [show r.sourceIndex = 150 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R119.tape R119.word (explicit_masks _) R119.groups
      R119.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R119.weights by decide +kernel]
        exact R119.endpoints_ok) (sorted_of_strict _ R119.strict)

theorem V2K14GroupRows014_covered : ∀ r ∈ V2K14MovingAffine00.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row112
  · exact row113
  · exact row114
  · exact row115
  · exact row116
  · exact row117
  · exact row118
  · exact row119

end DistinctCycleLengths.V2K14Moving.GroupChecks
