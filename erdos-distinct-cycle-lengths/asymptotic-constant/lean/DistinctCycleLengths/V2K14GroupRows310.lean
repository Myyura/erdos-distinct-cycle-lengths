module
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2480
public import DistinctCycleLengths.V2K14MidShape061
public import DistinctCycleLengths.V2K14GroupEvidence2481
public import DistinctCycleLengths.V2K14GroupEvidence2482
public import DistinctCycleLengths.V2K14MidShape012
public import DistinctCycleLengths.V2K14GroupEvidence2483
public import DistinctCycleLengths.V2K14MidShape057
public import DistinctCycleLengths.V2K14GroupEvidence2484
public import DistinctCycleLengths.V2K14MidShape105
public import DistinctCycleLengths.V2K14GroupEvidence2485
public import DistinctCycleLengths.V2K14MidShape130
public import DistinctCycleLengths.V2K14GroupEvidence2486
public import DistinctCycleLengths.V2K14GroupEvidence2487
public import DistinctCycleLengths.V2K14MidShape112

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2480 : RowHistogram (V2K14MovingAffine19.part6[0]) := by
  let r := V2K14MovingAffine19.part6[0]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2480.groups R2480.strict
  · rw [show r.sourceIndex = 2524 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2480.tape R2480.word (explicit_masks _) R2480.groups
      R2480.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2480.weights by decide +kernel]
        exact R2480.endpoints_ok) (sorted_of_strict _ R2480.strict)

theorem row2481 : RowHistogram (V2K14MovingAffine19.part6[1]) := by
  let r := V2K14MovingAffine19.part6[1]
  let s := MidSpectra.shape61
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2481.groups R2481.strict
  · rw [show r.sourceIndex = 2525 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2481.tape R2481.word (explicit_masks _) R2481.groups
      R2481.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2481.weights by decide +kernel]
        exact R2481.endpoints_ok) (sorted_of_strict _ R2481.strict)

theorem row2482 : RowHistogram (V2K14MovingAffine19.part6[2]) := by
  let r := V2K14MovingAffine19.part6[2]
  let s := MidSpectra.shape12
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2482.groups R2482.strict
  · rw [show r.sourceIndex = 2526 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 109 R2482.tape R2482.word (explicit_masks _) R2482.groups
      R2482.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2482.weights by decide +kernel]
        exact R2482.endpoints_ok) (sorted_of_strict _ R2482.strict)

theorem row2483 : RowHistogram (V2K14MovingAffine19.part6[3]) := by
  let r := V2K14MovingAffine19.part6[3]
  let s := MidSpectra.shape57
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2483.groups R2483.strict
  · rw [show r.sourceIndex = 2527 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 205 R2483.tape R2483.word (explicit_masks _) R2483.groups
      R2483.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2483.weights by decide +kernel]
        exact R2483.endpoints_ok) (sorted_of_strict _ R2483.strict)

theorem row2484 : RowHistogram (V2K14MovingAffine19.part6[4]) := by
  let r := V2K14MovingAffine19.part6[4]
  let s := MidSpectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2484.groups R2484.strict
  · rw [show r.sourceIndex = 2528 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2484.tape R2484.word (explicit_masks _) R2484.groups
      R2484.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2484.weights by decide +kernel]
        exact R2484.endpoints_ok) (sorted_of_strict _ R2484.strict)

theorem row2485 : RowHistogram (V2K14MovingAffine19.part6[5]) := by
  let r := V2K14MovingAffine19.part6[5]
  let s := MidSpectra.shape130
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2485.groups R2485.strict
  · rw [show r.sourceIndex = 2529 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2485.tape R2485.word (explicit_masks _) R2485.groups
      R2485.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2485.weights by decide +kernel]
        exact R2485.endpoints_ok) (sorted_of_strict _ R2485.strict)

theorem row2486 : RowHistogram (V2K14MovingAffine19.part6[6]) := by
  let r := V2K14MovingAffine19.part6[6]
  let s := MidSpectra.shape130
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2486.groups R2486.strict
  · rw [show r.sourceIndex = 2530 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 170 R2486.tape R2486.word (explicit_masks _) R2486.groups
      R2486.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2486.weights by decide +kernel]
        exact R2486.endpoints_ok) (sorted_of_strict _ R2486.strict)

theorem row2487 : RowHistogram (V2K14MovingAffine19.part6[7]) := by
  let r := V2K14MovingAffine19.part6[7]
  let s := MidSpectra.shape112
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2487.groups R2487.strict
  · rw [show r.sourceIndex = 2531 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 180 R2487.tape R2487.word (explicit_masks _) R2487.groups
      R2487.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2487.weights by decide +kernel]
        exact R2487.endpoints_ok) (sorted_of_strict _ R2487.strict)

theorem V2K14GroupRows310_covered : ∀ r ∈ V2K14MovingAffine19.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2480
  · exact row2481
  · exact row2482
  · exact row2483
  · exact row2484
  · exact row2485
  · exact row2486
  · exact row2487

end DistinctCycleLengths.V2K14Moving.GroupChecks
