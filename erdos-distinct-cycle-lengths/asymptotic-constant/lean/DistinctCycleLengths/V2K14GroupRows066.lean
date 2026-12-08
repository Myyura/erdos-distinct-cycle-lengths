module
public import DistinctCycleLengths.V2K14MovingAffine04
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0528
public import DistinctCycleLengths.V2K14Shape14
public import DistinctCycleLengths.V2K14GroupEvidence0529
public import DistinctCycleLengths.V2K14GroupEvidence0530
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0531
public import DistinctCycleLengths.V2K14GroupEvidence0532
public import DistinctCycleLengths.V2K14GroupEvidence0533
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0534
public import DistinctCycleLengths.V2K14GroupEvidence0535
public import DistinctCycleLengths.V2K14Shape29

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row528 : RowHistogram (V2K14MovingAffine04.part2[0]) := by
  let r := V2K14MovingAffine04.part2[0]
  let s := Spectra.shape58
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R528.groups R528.strict
  · rw [show r.sourceIndex = 559 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R528.tape R528.word (explicit_masks _) R528.groups
      R528.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R528.weights by decide +kernel]
        exact R528.endpoints_ok) (sorted_of_strict _ R528.strict)

theorem row529 : RowHistogram (V2K14MovingAffine04.part2[1]) := by
  let r := V2K14MovingAffine04.part2[1]
  let s := Spectra.shape58
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R529.groups R529.strict
  · rw [show r.sourceIndex = 560 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R529.tape R529.word (explicit_masks _) R529.groups
      R529.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R529.weights by decide +kernel]
        exact R529.endpoints_ok) (sorted_of_strict _ R529.strict)

theorem row530 : RowHistogram (V2K14MovingAffine04.part2[2]) := by
  let r := V2K14MovingAffine04.part2[2]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R530.groups R530.strict
  · rw [show r.sourceIndex = 561 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R530.tape R530.word (explicit_masks _) R530.groups
      R530.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R530.weights by decide +kernel]
        exact R530.endpoints_ok) (sorted_of_strict _ R530.strict)

theorem row531 : RowHistogram (V2K14MovingAffine04.part2[3]) := by
  let r := V2K14MovingAffine04.part2[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R531.groups R531.strict
  · rw [show r.sourceIndex = 562 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R531.tape R531.word (explicit_masks _) R531.groups
      R531.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R531.weights by decide +kernel]
        exact R531.endpoints_ok) (sorted_of_strict _ R531.strict)

theorem row532 : RowHistogram (V2K14MovingAffine04.part2[4]) := by
  let r := V2K14MovingAffine04.part2[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R532.groups R532.strict
  · rw [show r.sourceIndex = 563 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R532.tape R532.word (explicit_masks _) R532.groups
      R532.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R532.weights by decide +kernel]
        exact R532.endpoints_ok) (sorted_of_strict _ R532.strict)

theorem row533 : RowHistogram (V2K14MovingAffine04.part2[5]) := by
  let r := V2K14MovingAffine04.part2[5]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R533.groups R533.strict
  · rw [show r.sourceIndex = 564 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R533.tape R533.word (explicit_masks _) R533.groups
      R533.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R533.weights by decide +kernel]
        exact R533.endpoints_ok) (sorted_of_strict _ R533.strict)

theorem row534 : RowHistogram (V2K14MovingAffine04.part2[6]) := by
  let r := V2K14MovingAffine04.part2[6]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R534.groups R534.strict
  · rw [show r.sourceIndex = 565 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R534.tape R534.word (explicit_masks _) R534.groups
      R534.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R534.weights by decide +kernel]
        exact R534.endpoints_ok) (sorted_of_strict _ R534.strict)

theorem row535 : RowHistogram (V2K14MovingAffine04.part2[7]) := by
  let r := V2K14MovingAffine04.part2[7]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R535.groups R535.strict
  · rw [show r.sourceIndex = 566 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R535.tape R535.word (explicit_masks _) R535.groups
      R535.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R535.weights by decide +kernel]
        exact R535.endpoints_ok) (sorted_of_strict _ R535.strict)

theorem V2K14GroupRows066_covered : ∀ r ∈ V2K14MovingAffine04.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row528
  · exact row529
  · exact row530
  · exact row531
  · exact row532
  · exact row533
  · exact row534
  · exact row535

end DistinctCycleLengths.V2K14Moving.GroupChecks
