module
public import DistinctCycleLengths.V2K14MovingAffine02
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0352
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence0353
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence0354
public import DistinctCycleLengths.V2K14GroupEvidence0355
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0356
public import DistinctCycleLengths.V2K14GroupEvidence0357
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence0358
public import DistinctCycleLengths.V2K14GroupEvidence0359

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row352 : RowHistogram (V2K14MovingAffine02.part12[0]) := by
  let r := V2K14MovingAffine02.part12[0]
  let s := Spectra.shape102
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R352.groups R352.strict
  · rw [show r.sourceIndex = 383 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R352.tape R352.word (explicit_masks _) R352.groups
      R352.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R352.weights by decide +kernel]
        exact R352.endpoints_ok) (sorted_of_strict _ R352.strict)

theorem row353 : RowHistogram (V2K14MovingAffine02.part12[1]) := by
  let r := V2K14MovingAffine02.part12[1]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R353.groups R353.strict
  · rw [show r.sourceIndex = 384 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R353.tape R353.word (explicit_masks _) R353.groups
      R353.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R353.weights by decide +kernel]
        exact R353.endpoints_ok) (sorted_of_strict _ R353.strict)

theorem row354 : RowHistogram (V2K14MovingAffine02.part12[2]) := by
  let r := V2K14MovingAffine02.part12[2]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R354.groups R354.strict
  · rw [show r.sourceIndex = 385 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R354.tape R354.word (explicit_masks _) R354.groups
      R354.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R354.weights by decide +kernel]
        exact R354.endpoints_ok) (sorted_of_strict _ R354.strict)

theorem row355 : RowHistogram (V2K14MovingAffine02.part12[3]) := by
  let r := V2K14MovingAffine02.part12[3]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R355.groups R355.strict
  · rw [show r.sourceIndex = 386 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R355.tape R355.word (explicit_masks _) R355.groups
      R355.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R355.weights by decide +kernel]
        exact R355.endpoints_ok) (sorted_of_strict _ R355.strict)

theorem row356 : RowHistogram (V2K14MovingAffine02.part12[4]) := by
  let r := V2K14MovingAffine02.part12[4]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R356.groups R356.strict
  · rw [show r.sourceIndex = 387 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R356.tape R356.word (explicit_masks _) R356.groups
      R356.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R356.weights by decide +kernel]
        exact R356.endpoints_ok) (sorted_of_strict _ R356.strict)

theorem row357 : RowHistogram (V2K14MovingAffine02.part12[5]) := by
  let r := V2K14MovingAffine02.part12[5]
  let s := Spectra.shape135
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R357.groups R357.strict
  · rw [show r.sourceIndex = 388 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R357.tape R357.word (explicit_masks _) R357.groups
      R357.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R357.weights by decide +kernel]
        exact R357.endpoints_ok) (sorted_of_strict _ R357.strict)

theorem row358 : RowHistogram (V2K14MovingAffine02.part12[6]) := by
  let r := V2K14MovingAffine02.part12[6]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R358.groups R358.strict
  · rw [show r.sourceIndex = 389 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R358.tape R358.word (explicit_masks _) R358.groups
      R358.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R358.weights by decide +kernel]
        exact R358.endpoints_ok) (sorted_of_strict _ R358.strict)

theorem row359 : RowHistogram (V2K14MovingAffine02.part12[7]) := by
  let r := V2K14MovingAffine02.part12[7]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R359.groups R359.strict
  · rw [show r.sourceIndex = 390 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R359.tape R359.word (explicit_masks _) R359.groups
      R359.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R359.weights by decide +kernel]
        exact R359.endpoints_ok) (sorted_of_strict _ R359.strict)

theorem V2K14GroupRows044_covered : ∀ r ∈ V2K14MovingAffine02.part12, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row352
  · exact row353
  · exact row354
  · exact row355
  · exact row356
  · exact row357
  · exact row358
  · exact row359

end DistinctCycleLengths.V2K14Moving.GroupChecks
