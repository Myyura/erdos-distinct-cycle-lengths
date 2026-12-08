module
public import DistinctCycleLengths.V2K14MovingAffine10
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1400
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1401
public import DistinctCycleLengths.V2K14Shape24
public import DistinctCycleLengths.V2K14GroupEvidence1402
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1403
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence1404
public import DistinctCycleLengths.V2K14GroupEvidence1405
public import DistinctCycleLengths.V2K14Shape13
public import DistinctCycleLengths.V2K14GroupEvidence1406
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence1407
public import DistinctCycleLengths.V2K14Shape31

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1400 : RowHistogram (V2K14MovingAffine10.part15[0]) := by
  let r := V2K14MovingAffine10.part15[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1400.groups R1400.strict
  · rw [show r.sourceIndex = 1431 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1400.tape R1400.word (explicit_masks _) R1400.groups
      R1400.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1400.weights by decide +kernel]
        exact R1400.endpoints_ok) (sorted_of_strict _ R1400.strict)

theorem row1401 : RowHistogram (V2K14MovingAffine10.part15[1]) := by
  let r := V2K14MovingAffine10.part15[1]
  let s := Spectra.shape96
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1401.groups R1401.strict
  · rw [show r.sourceIndex = 1432 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1401.tape R1401.word (explicit_masks _) R1401.groups
      R1401.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1401.weights by decide +kernel]
        exact R1401.endpoints_ok) (sorted_of_strict _ R1401.strict)

theorem row1402 : RowHistogram (V2K14MovingAffine10.part15[2]) := by
  let r := V2K14MovingAffine10.part15[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1402.groups R1402.strict
  · rw [show r.sourceIndex = 1433 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1402.tape R1402.word (explicit_masks _) R1402.groups
      R1402.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1402.weights by decide +kernel]
        exact R1402.endpoints_ok) (sorted_of_strict _ R1402.strict)

theorem row1403 : RowHistogram (V2K14MovingAffine10.part15[3]) := by
  let r := V2K14MovingAffine10.part15[3]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1403.groups R1403.strict
  · rw [show r.sourceIndex = 1434 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1403.tape R1403.word (explicit_masks _) R1403.groups
      R1403.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1403.weights by decide +kernel]
        exact R1403.endpoints_ok) (sorted_of_strict _ R1403.strict)

theorem row1404 : RowHistogram (V2K14MovingAffine10.part15[4]) := by
  let r := V2K14MovingAffine10.part15[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1404.groups R1404.strict
  · rw [show r.sourceIndex = 1435 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1404.tape R1404.word (explicit_masks _) R1404.groups
      R1404.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1404.weights by decide +kernel]
        exact R1404.endpoints_ok) (sorted_of_strict _ R1404.strict)

theorem row1405 : RowHistogram (V2K14MovingAffine10.part15[5]) := by
  let r := V2K14MovingAffine10.part15[5]
  let s := Spectra.shape55
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1405.groups R1405.strict
  · rw [show r.sourceIndex = 1436 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1405.tape R1405.word (explicit_masks _) R1405.groups
      R1405.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1405.weights by decide +kernel]
        exact R1405.endpoints_ok) (sorted_of_strict _ R1405.strict)

theorem row1406 : RowHistogram (V2K14MovingAffine10.part15[6]) := by
  let r := V2K14MovingAffine10.part15[6]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1406.groups R1406.strict
  · rw [show r.sourceIndex = 1437 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1406.tape R1406.word (explicit_masks _) R1406.groups
      R1406.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1406.weights by decide +kernel]
        exact R1406.endpoints_ok) (sorted_of_strict _ R1406.strict)

theorem row1407 : RowHistogram (V2K14MovingAffine10.part15[7]) := by
  let r := V2K14MovingAffine10.part15[7]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1407.groups R1407.strict
  · rw [show r.sourceIndex = 1438 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1407.tape R1407.word (explicit_masks _) R1407.groups
      R1407.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1407.weights by decide +kernel]
        exact R1407.endpoints_ok) (sorted_of_strict _ R1407.strict)

theorem V2K14GroupRows175_covered : ∀ r ∈ V2K14MovingAffine10.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1400
  · exact row1401
  · exact row1402
  · exact row1403
  · exact row1404
  · exact row1405
  · exact row1406
  · exact row1407

end DistinctCycleLengths.V2K14Moving.GroupChecks
