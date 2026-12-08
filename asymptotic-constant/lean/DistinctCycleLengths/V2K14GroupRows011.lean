module
public import DistinctCycleLengths.V2K14MovingAffine00
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0088
public import DistinctCycleLengths.V2K14Shape13
public import DistinctCycleLengths.V2K14GroupEvidence0089
public import DistinctCycleLengths.V2K14Shape18
public import DistinctCycleLengths.V2K14GroupEvidence0090
public import DistinctCycleLengths.V2K14Shape14
public import DistinctCycleLengths.V2K14GroupEvidence0091
public import DistinctCycleLengths.V2K14GroupEvidence0092
public import DistinctCycleLengths.V2K14GroupEvidence0093
public import DistinctCycleLengths.V2K14Shape15
public import DistinctCycleLengths.V2K14GroupEvidence0094
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence0095
public import DistinctCycleLengths.V2K14Shape28

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row88 : RowHistogram (V2K14MovingAffine00.part11[0]) := by
  let r := V2K14MovingAffine00.part11[0]
  let s := Spectra.shape55
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R88.groups R88.strict
  · rw [show r.sourceIndex = 105 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R88.tape R88.word (explicit_masks _) R88.groups
      R88.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R88.weights by decide +kernel]
        exact R88.endpoints_ok) (sorted_of_strict _ R88.strict)

theorem row89 : RowHistogram (V2K14MovingAffine00.part11[1]) := by
  let r := V2K14MovingAffine00.part11[1]
  let s := Spectra.shape72
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R89.groups R89.strict
  · rw [show r.sourceIndex = 106 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R89.tape R89.word (explicit_masks _) R89.groups
      R89.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R89.weights by decide +kernel]
        exact R89.endpoints_ok) (sorted_of_strict _ R89.strict)

theorem row90 : RowHistogram (V2K14MovingAffine00.part11[2]) := by
  let r := V2K14MovingAffine00.part11[2]
  let s := Spectra.shape58
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R90.groups R90.strict
  · rw [show r.sourceIndex = 107 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R90.tape R90.word (explicit_masks _) R90.groups
      R90.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R90.weights by decide +kernel]
        exact R90.endpoints_ok) (sorted_of_strict _ R90.strict)

theorem row91 : RowHistogram (V2K14MovingAffine00.part11[3]) := by
  let r := V2K14MovingAffine00.part11[3]
  let s := Spectra.shape72
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R91.groups R91.strict
  · rw [show r.sourceIndex = 108 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R91.tape R91.word (explicit_masks _) R91.groups
      R91.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R91.weights by decide +kernel]
        exact R91.endpoints_ok) (sorted_of_strict _ R91.strict)

theorem row92 : RowHistogram (V2K14MovingAffine00.part11[4]) := by
  let r := V2K14MovingAffine00.part11[4]
  let s := Spectra.shape55
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R92.groups R92.strict
  · rw [show r.sourceIndex = 109 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R92.tape R92.word (explicit_masks _) R92.groups
      R92.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R92.weights by decide +kernel]
        exact R92.endpoints_ok) (sorted_of_strict _ R92.strict)

theorem row93 : RowHistogram (V2K14MovingAffine00.part11[5]) := by
  let r := V2K14MovingAffine00.part11[5]
  let s := Spectra.shape62
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R93.groups R93.strict
  · rw [show r.sourceIndex = 110 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R93.tape R93.word (explicit_masks _) R93.groups
      R93.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R93.weights by decide +kernel]
        exact R93.endpoints_ok) (sorted_of_strict _ R93.strict)

theorem row94 : RowHistogram (V2K14MovingAffine00.part11[6]) := by
  let r := V2K14MovingAffine00.part11[6]
  let s := Spectra.shape158
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R94.groups R94.strict
  · rw [show r.sourceIndex = 125 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R94.tape R94.word (explicit_masks _) R94.groups
      R94.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R94.weights by decide +kernel]
        exact R94.endpoints_ok) (sorted_of_strict _ R94.strict)

theorem row95 : RowHistogram (V2K14MovingAffine00.part11[7]) := by
  let r := V2K14MovingAffine00.part11[7]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R95.groups R95.strict
  · rw [show r.sourceIndex = 126 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R95.tape R95.word (explicit_masks _) R95.groups
      R95.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R95.weights by decide +kernel]
        exact R95.endpoints_ok) (sorted_of_strict _ R95.strict)

theorem V2K14GroupRows011_covered : ∀ r ∈ V2K14MovingAffine00.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
  · exact row95

end DistinctCycleLengths.V2K14Moving.GroupChecks
