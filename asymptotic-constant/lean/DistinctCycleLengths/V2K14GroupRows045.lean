module
public import DistinctCycleLengths.V2K14MovingAffine02
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0360
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0361
public import DistinctCycleLengths.V2K14GroupEvidence0362
public import DistinctCycleLengths.V2K14GroupEvidence0363
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence0364
public import DistinctCycleLengths.V2K14GroupEvidence0365
public import DistinctCycleLengths.V2K14GroupEvidence0366
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence0367

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row360 : RowHistogram (V2K14MovingAffine02.part13[0]) := by
  let r := V2K14MovingAffine02.part13[0]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R360.groups R360.strict
  · rw [show r.sourceIndex = 391 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R360.tape R360.word (explicit_masks _) R360.groups
      R360.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R360.weights by decide +kernel]
        exact R360.endpoints_ok) (sorted_of_strict _ R360.strict)

theorem row361 : RowHistogram (V2K14MovingAffine02.part13[1]) := by
  let r := V2K14MovingAffine02.part13[1]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R361.groups R361.strict
  · rw [show r.sourceIndex = 392 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R361.tape R361.word (explicit_masks _) R361.groups
      R361.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R361.weights by decide +kernel]
        exact R361.endpoints_ok) (sorted_of_strict _ R361.strict)

theorem row362 : RowHistogram (V2K14MovingAffine02.part13[2]) := by
  let r := V2K14MovingAffine02.part13[2]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R362.groups R362.strict
  · rw [show r.sourceIndex = 393 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R362.tape R362.word (explicit_masks _) R362.groups
      R362.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R362.weights by decide +kernel]
        exact R362.endpoints_ok) (sorted_of_strict _ R362.strict)

theorem row363 : RowHistogram (V2K14MovingAffine02.part13[3]) := by
  let r := V2K14MovingAffine02.part13[3]
  let s := Spectra.shape101
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R363.groups R363.strict
  · rw [show r.sourceIndex = 394 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R363.tape R363.word (explicit_masks _) R363.groups
      R363.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R363.weights by decide +kernel]
        exact R363.endpoints_ok) (sorted_of_strict _ R363.strict)

theorem row364 : RowHistogram (V2K14MovingAffine02.part13[4]) := by
  let r := V2K14MovingAffine02.part13[4]
  let s := Spectra.shape101
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R364.groups R364.strict
  · rw [show r.sourceIndex = 395 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R364.tape R364.word (explicit_masks _) R364.groups
      R364.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R364.weights by decide +kernel]
        exact R364.endpoints_ok) (sorted_of_strict _ R364.strict)

theorem row365 : RowHistogram (V2K14MovingAffine02.part13[5]) := by
  let r := V2K14MovingAffine02.part13[5]
  let s := Spectra.shape101
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R365.groups R365.strict
  · rw [show r.sourceIndex = 396 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R365.tape R365.word (explicit_masks _) R365.groups
      R365.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R365.weights by decide +kernel]
        exact R365.endpoints_ok) (sorted_of_strict _ R365.strict)

theorem row366 : RowHistogram (V2K14MovingAffine02.part13[6]) := by
  let r := V2K14MovingAffine02.part13[6]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R366.groups R366.strict
  · rw [show r.sourceIndex = 397 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R366.tape R366.word (explicit_masks _) R366.groups
      R366.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R366.weights by decide +kernel]
        exact R366.endpoints_ok) (sorted_of_strict _ R366.strict)

theorem row367 : RowHistogram (V2K14MovingAffine02.part13[7]) := by
  let r := V2K14MovingAffine02.part13[7]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R367.groups R367.strict
  · rw [show r.sourceIndex = 398 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R367.tape R367.word (explicit_masks _) R367.groups
      R367.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R367.weights by decide +kernel]
        exact R367.endpoints_ok) (sorted_of_strict _ R367.strict)

theorem V2K14GroupRows045_covered : ∀ r ∈ V2K14MovingAffine02.part13, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row360
  · exact row361
  · exact row362
  · exact row363
  · exact row364
  · exact row365
  · exact row366
  · exact row367

end DistinctCycleLengths.V2K14Moving.GroupChecks
