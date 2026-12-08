module
public import DistinctCycleLengths.V2K14MovingAffine19
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence2544
public import DistinctCycleLengths.V2K14MidShape063
public import DistinctCycleLengths.V2K14GroupEvidence2545
public import DistinctCycleLengths.V2K14LargeTape043
public import DistinctCycleLengths.V2K14GroupEvidence2546
public import DistinctCycleLengths.V2K14LargeTape019
public import DistinctCycleLengths.V2K14GroupEvidence2547
public import DistinctCycleLengths.V2K14LargeTape304
public import DistinctCycleLengths.V2K14GroupEvidence2548
public import DistinctCycleLengths.V2K14GroupEvidence2549
public import DistinctCycleLengths.V2K14LargeTape184
public import DistinctCycleLengths.V2K14GroupEvidence2550
public import DistinctCycleLengths.V2K14MidShape090
public import DistinctCycleLengths.V2K14GroupEvidence2551
public import DistinctCycleLengths.V2K14MidShape108

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row2544 : RowHistogram (V2K14MovingAffine19.part14[0]) := by
  let r := V2K14MovingAffine19.part14[0]
  let s := MidSpectra.shape63
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2544.groups R2544.strict
  · rw [show r.sourceIndex = 2588 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 207 R2544.tape R2544.word (explicit_masks _) R2544.groups
      R2544.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2544.weights by decide +kernel]
        exact R2544.endpoints_ok) (sorted_of_strict _ R2544.strict)

theorem row2545 : RowHistogram (V2K14MovingAffine19.part14[1]) := by
  let r := V2K14MovingAffine19.part14[1]
  let s := (LargeSpectra.data43.complete LargeSpectra.valid43 LargeSpectra.unique43)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2545.groups R2545.strict
  · rw [show r.sourceIndex = 2589 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2545.tape R2545.word (canonical_masks LargeSpectra.data43 LargeSpectra.valid43 LargeSpectra.unique43 LargeSpectra.Tape043.bits LargeSpectra.Tape043.valid) R2545.groups
      R2545.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2545.weights by decide +kernel]
        exact R2545.endpoints_ok) (sorted_of_strict _ R2545.strict)

theorem row2546 : RowHistogram (V2K14MovingAffine19.part14[2]) := by
  let r := V2K14MovingAffine19.part14[2]
  let s := (LargeSpectra.data19.complete LargeSpectra.valid19 LargeSpectra.unique19)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2546.groups R2546.strict
  · rw [show r.sourceIndex = 2590 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 512 R2546.tape R2546.word (canonical_masks LargeSpectra.data19 LargeSpectra.valid19 LargeSpectra.unique19 LargeSpectra.Tape019.bits LargeSpectra.Tape019.valid) R2546.groups
      R2546.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2546.weights by decide +kernel]
        exact R2546.endpoints_ok) (sorted_of_strict _ R2546.strict)

theorem row2547 : RowHistogram (V2K14MovingAffine19.part14[3]) := by
  let r := V2K14MovingAffine19.part14[3]
  let s := (LargeSpectra.data304.complete LargeSpectra.valid304 LargeSpectra.unique304)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2547.groups R2547.strict
  · rw [show r.sourceIndex = 2591 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2547.tape R2547.word (canonical_masks LargeSpectra.data304 LargeSpectra.valid304 LargeSpectra.unique304 LargeSpectra.Tape304.bits LargeSpectra.Tape304.valid) R2547.groups
      R2547.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2547.weights by decide +kernel]
        exact R2547.endpoints_ok) (sorted_of_strict _ R2547.strict)

theorem row2548 : RowHistogram (V2K14MovingAffine19.part14[4]) := by
  let r := V2K14MovingAffine19.part14[4]
  let s := (LargeSpectra.data304.complete LargeSpectra.valid304 LargeSpectra.unique304)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2548.groups R2548.strict
  · rw [show r.sourceIndex = 2592 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 2048 R2548.tape R2548.word (canonical_masks LargeSpectra.data304 LargeSpectra.valid304 LargeSpectra.unique304 LargeSpectra.Tape304.bits LargeSpectra.Tape304.valid) R2548.groups
      R2548.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2548.weights by decide +kernel]
        exact R2548.endpoints_ok) (sorted_of_strict _ R2548.strict)

theorem row2549 : RowHistogram (V2K14MovingAffine19.part14[5]) := by
  let r := V2K14MovingAffine19.part14[5]
  let s := (LargeSpectra.data184.complete LargeSpectra.valid184 LargeSpectra.unique184)
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2549.groups R2549.strict
  · rw [show r.sourceIndex = 2593 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 1024 R2549.tape R2549.word (canonical_masks LargeSpectra.data184 LargeSpectra.valid184 LargeSpectra.unique184 LargeSpectra.Tape184.bits LargeSpectra.Tape184.valid) R2549.groups
      R2549.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2549.weights by decide +kernel]
        exact R2549.endpoints_ok) (sorted_of_strict _ R2549.strict)

theorem row2550 : RowHistogram (V2K14MovingAffine19.part14[6]) := by
  let r := V2K14MovingAffine19.part14[6]
  let s := MidSpectra.shape90
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2550.groups R2550.strict
  · rw [show r.sourceIndex = 2594 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 200 R2550.tape R2550.word (explicit_masks _) R2550.groups
      R2550.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2550.weights by decide +kernel]
        exact R2550.endpoints_ok) (sorted_of_strict _ R2550.strict)

theorem row2551 : RowHistogram (V2K14MovingAffine19.part14[7]) := by
  let r := V2K14MovingAffine19.part14[7]
  let s := MidSpectra.shape108
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R2551.groups R2551.strict
  · rw [show r.sourceIndex = 2595 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 179 R2551.tape R2551.word (explicit_masks _) R2551.groups
      R2551.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R2551.weights by decide +kernel]
        exact R2551.endpoints_ok) (sorted_of_strict _ R2551.strict)

theorem V2K14GroupRows318_covered : ∀ r ∈ V2K14MovingAffine19.part14, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row2544
  · exact row2545
  · exact row2546
  · exact row2547
  · exact row2548
  · exact row2549
  · exact row2550
  · exact row2551

end DistinctCycleLengths.V2K14Moving.GroupChecks
