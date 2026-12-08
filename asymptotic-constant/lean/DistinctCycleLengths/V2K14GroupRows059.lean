module
public import DistinctCycleLengths.V2K14MovingAffine03
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0472
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0473
public import DistinctCycleLengths.V2K14Shape23
public import DistinctCycleLengths.V2K14GroupEvidence0474
public import DistinctCycleLengths.V2K14GroupEvidence0475
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence0476
public import DistinctCycleLengths.V2K14GroupEvidence0477
public import DistinctCycleLengths.V2K14GroupEvidence0478
public import DistinctCycleLengths.V2K14GroupEvidence0479

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row472 : RowHistogram (V2K14MovingAffine03.part11[0]) := by
  let r := V2K14MovingAffine03.part11[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R472.groups R472.strict
  · rw [show r.sourceIndex = 503 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R472.tape R472.word (explicit_masks _) R472.groups
      R472.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R472.weights by decide +kernel]
        exact R472.endpoints_ok) (sorted_of_strict _ R472.strict)

theorem row473 : RowHistogram (V2K14MovingAffine03.part11[1]) := by
  let r := V2K14MovingAffine03.part11[1]
  let s := Spectra.shape92
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R473.groups R473.strict
  · rw [show r.sourceIndex = 504 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R473.tape R473.word (explicit_masks _) R473.groups
      R473.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R473.weights by decide +kernel]
        exact R473.endpoints_ok) (sorted_of_strict _ R473.strict)

theorem row474 : RowHistogram (V2K14MovingAffine03.part11[2]) := by
  let r := V2K14MovingAffine03.part11[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R474.groups R474.strict
  · rw [show r.sourceIndex = 505 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R474.tape R474.word (explicit_masks _) R474.groups
      R474.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R474.weights by decide +kernel]
        exact R474.endpoints_ok) (sorted_of_strict _ R474.strict)

theorem row475 : RowHistogram (V2K14MovingAffine03.part11[3]) := by
  let r := V2K14MovingAffine03.part11[3]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R475.groups R475.strict
  · rw [show r.sourceIndex = 506 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R475.tape R475.word (explicit_masks _) R475.groups
      R475.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R475.weights by decide +kernel]
        exact R475.endpoints_ok) (sorted_of_strict _ R475.strict)

theorem row476 : RowHistogram (V2K14MovingAffine03.part11[4]) := by
  let r := V2K14MovingAffine03.part11[4]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R476.groups R476.strict
  · rw [show r.sourceIndex = 507 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R476.tape R476.word (explicit_masks _) R476.groups
      R476.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R476.weights by decide +kernel]
        exact R476.endpoints_ok) (sorted_of_strict _ R476.strict)

theorem row477 : RowHistogram (V2K14MovingAffine03.part11[5]) := by
  let r := V2K14MovingAffine03.part11[5]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R477.groups R477.strict
  · rw [show r.sourceIndex = 508 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R477.tape R477.word (explicit_masks _) R477.groups
      R477.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R477.weights by decide +kernel]
        exact R477.endpoints_ok) (sorted_of_strict _ R477.strict)

theorem row478 : RowHistogram (V2K14MovingAffine03.part11[6]) := by
  let r := V2K14MovingAffine03.part11[6]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R478.groups R478.strict
  · rw [show r.sourceIndex = 509 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R478.tape R478.word (explicit_masks _) R478.groups
      R478.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R478.weights by decide +kernel]
        exact R478.endpoints_ok) (sorted_of_strict _ R478.strict)

theorem row479 : RowHistogram (V2K14MovingAffine03.part11[7]) := by
  let r := V2K14MovingAffine03.part11[7]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R479.groups R479.strict
  · rw [show r.sourceIndex = 510 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R479.tape R479.word (explicit_masks _) R479.groups
      R479.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R479.weights by decide +kernel]
        exact R479.endpoints_ok) (sorted_of_strict _ R479.strict)

theorem V2K14GroupRows059_covered : ∀ r ∈ V2K14MovingAffine03.part11, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row472
  · exact row473
  · exact row474
  · exact row475
  · exact row476
  · exact row477
  · exact row478
  · exact row479

end DistinctCycleLengths.V2K14Moving.GroupChecks
