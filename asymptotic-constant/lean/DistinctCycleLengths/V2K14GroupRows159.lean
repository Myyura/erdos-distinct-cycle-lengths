module
public import DistinctCycleLengths.V2K14MovingAffine09
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1272
public import DistinctCycleLengths.V2K14Shape18
public import DistinctCycleLengths.V2K14GroupEvidence1273
public import DistinctCycleLengths.V2K14Shape37
public import DistinctCycleLengths.V2K14GroupEvidence1274
public import DistinctCycleLengths.V2K14Shape23
public import DistinctCycleLengths.V2K14GroupEvidence1275
public import DistinctCycleLengths.V2K14Shape38
public import DistinctCycleLengths.V2K14GroupEvidence1276
public import DistinctCycleLengths.V2K14Shape32
public import DistinctCycleLengths.V2K14GroupEvidence1277
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence1278
public import DistinctCycleLengths.V2K14Shape19
public import DistinctCycleLengths.V2K14GroupEvidence1279

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1272 : RowHistogram (V2K14MovingAffine09.part15[0]) := by
  let r := V2K14MovingAffine09.part15[0]
  let s := Spectra.shape75
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1272.groups R1272.strict
  · rw [show r.sourceIndex = 1303 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1272.tape R1272.word (explicit_masks _) R1272.groups
      R1272.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1272.weights by decide +kernel]
        exact R1272.endpoints_ok) (sorted_of_strict _ R1272.strict)

theorem row1273 : RowHistogram (V2K14MovingAffine09.part15[1]) := by
  let r := V2K14MovingAffine09.part15[1]
  let s := Spectra.shape149
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1273.groups R1273.strict
  · rw [show r.sourceIndex = 1304 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1273.tape R1273.word (explicit_masks _) R1273.groups
      R1273.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1273.weights by decide +kernel]
        exact R1273.endpoints_ok) (sorted_of_strict _ R1273.strict)

theorem row1274 : RowHistogram (V2K14MovingAffine09.part15[2]) := by
  let r := V2K14MovingAffine09.part15[2]
  let s := Spectra.shape94
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1274.groups R1274.strict
  · rw [show r.sourceIndex = 1305 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1274.tape R1274.word (explicit_masks _) R1274.groups
      R1274.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1274.weights by decide +kernel]
        exact R1274.endpoints_ok) (sorted_of_strict _ R1274.strict)

theorem row1275 : RowHistogram (V2K14MovingAffine09.part15[3]) := by
  let r := V2K14MovingAffine09.part15[3]
  let s := Spectra.shape152
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1275.groups R1275.strict
  · rw [show r.sourceIndex = 1306 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1275.tape R1275.word (explicit_masks _) R1275.groups
      R1275.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1275.weights by decide +kernel]
        exact R1275.endpoints_ok) (sorted_of_strict _ R1275.strict)

theorem row1276 : RowHistogram (V2K14MovingAffine09.part15[4]) := by
  let r := V2K14MovingAffine09.part15[4]
  let s := Spectra.shape131
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1276.groups R1276.strict
  · rw [show r.sourceIndex = 1307 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1276.tape R1276.word (explicit_masks _) R1276.groups
      R1276.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1276.weights by decide +kernel]
        exact R1276.endpoints_ok) (sorted_of_strict _ R1276.strict)

theorem row1277 : RowHistogram (V2K14MovingAffine09.part15[5]) := by
  let r := V2K14MovingAffine09.part15[5]
  let s := Spectra.shape81
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1277.groups R1277.strict
  · rw [show r.sourceIndex = 1308 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1277.tape R1277.word (explicit_masks _) R1277.groups
      R1277.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1277.weights by decide +kernel]
        exact R1277.endpoints_ok) (sorted_of_strict _ R1277.strict)

theorem row1278 : RowHistogram (V2K14MovingAffine09.part15[6]) := by
  let r := V2K14MovingAffine09.part15[6]
  let s := Spectra.shape79
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1278.groups R1278.strict
  · rw [show r.sourceIndex = 1309 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1278.tape R1278.word (explicit_masks _) R1278.groups
      R1278.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1278.weights by decide +kernel]
        exact R1278.endpoints_ok) (sorted_of_strict _ R1278.strict)

theorem row1279 : RowHistogram (V2K14MovingAffine09.part15[7]) := by
  let r := V2K14MovingAffine09.part15[7]
  let s := Spectra.shape128
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1279.groups R1279.strict
  · rw [show r.sourceIndex = 1310 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 53 R1279.tape R1279.word (explicit_masks _) R1279.groups
      R1279.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1279.weights by decide +kernel]
        exact R1279.endpoints_ok) (sorted_of_strict _ R1279.strict)

theorem V2K14GroupRows159_covered : ∀ r ∈ V2K14MovingAffine09.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1272
  · exact row1273
  · exact row1274
  · exact row1275
  · exact row1276
  · exact row1277
  · exact row1278
  · exact row1279

end DistinctCycleLengths.V2K14Moving.GroupChecks
