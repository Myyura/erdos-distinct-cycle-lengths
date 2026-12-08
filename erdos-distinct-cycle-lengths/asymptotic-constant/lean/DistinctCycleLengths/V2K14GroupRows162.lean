module
public import DistinctCycleLengths.V2K14MovingAffine10
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1296
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1297
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence1298
public import DistinctCycleLengths.V2K14GroupEvidence1299
public import DistinctCycleLengths.V2K14Shape21
public import DistinctCycleLengths.V2K14GroupEvidence1300
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1301
public import DistinctCycleLengths.V2K14GroupEvidence1302
public import DistinctCycleLengths.V2K14Shape37
public import DistinctCycleLengths.V2K14GroupEvidence1303
public import DistinctCycleLengths.V2K14Shape28

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1296 : RowHistogram (V2K14MovingAffine10.part2[0]) := by
  let r := V2K14MovingAffine10.part2[0]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1296.groups R1296.strict
  · rw [show r.sourceIndex = 1327 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1296.tape R1296.word (explicit_masks _) R1296.groups
      R1296.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1296.weights by decide +kernel]
        exact R1296.endpoints_ok) (sorted_of_strict _ R1296.strict)

theorem row1297 : RowHistogram (V2K14MovingAffine10.part2[1]) := by
  let r := V2K14MovingAffine10.part2[1]
  let s := Spectra.shape101
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1297.groups R1297.strict
  · rw [show r.sourceIndex = 1328 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1297.tape R1297.word (explicit_masks _) R1297.groups
      R1297.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1297.weights by decide +kernel]
        exact R1297.endpoints_ok) (sorted_of_strict _ R1297.strict)

theorem row1298 : RowHistogram (V2K14MovingAffine10.part2[2]) := by
  let r := V2K14MovingAffine10.part2[2]
  let s := Spectra.shape50
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1298.groups R1298.strict
  · rw [show r.sourceIndex = 1329 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1298.tape R1298.word (explicit_masks _) R1298.groups
      R1298.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1298.weights by decide +kernel]
        exact R1298.endpoints_ok) (sorted_of_strict _ R1298.strict)

theorem row1299 : RowHistogram (V2K14MovingAffine10.part2[3]) := by
  let r := V2K14MovingAffine10.part2[3]
  let s := Spectra.shape84
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1299.groups R1299.strict
  · rw [show r.sourceIndex = 1330 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1299.tape R1299.word (explicit_masks _) R1299.groups
      R1299.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1299.weights by decide +kernel]
        exact R1299.endpoints_ok) (sorted_of_strict _ R1299.strict)

theorem row1300 : RowHistogram (V2K14MovingAffine10.part2[4]) := by
  let r := V2K14MovingAffine10.part2[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1300.groups R1300.strict
  · rw [show r.sourceIndex = 1331 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1300.tape R1300.word (explicit_masks _) R1300.groups
      R1300.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1300.weights by decide +kernel]
        exact R1300.endpoints_ok) (sorted_of_strict _ R1300.strict)

theorem row1301 : RowHistogram (V2K14MovingAffine10.part2[5]) := by
  let r := V2K14MovingAffine10.part2[5]
  let s := Spectra.shape100
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1301.groups R1301.strict
  · rw [show r.sourceIndex = 1332 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R1301.tape R1301.word (explicit_masks _) R1301.groups
      R1301.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1301.weights by decide +kernel]
        exact R1301.endpoints_ok) (sorted_of_strict _ R1301.strict)

theorem row1302 : RowHistogram (V2K14MovingAffine10.part2[6]) := by
  let r := V2K14MovingAffine10.part2[6]
  let s := Spectra.shape149
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1302.groups R1302.strict
  · rw [show r.sourceIndex = 1333 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1302.tape R1302.word (explicit_masks _) R1302.groups
      R1302.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1302.weights by decide +kernel]
        exact R1302.endpoints_ok) (sorted_of_strict _ R1302.strict)

theorem row1303 : RowHistogram (V2K14MovingAffine10.part2[7]) := by
  let r := V2K14MovingAffine10.part2[7]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1303.groups R1303.strict
  · rw [show r.sourceIndex = 1334 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1303.tape R1303.word (explicit_masks _) R1303.groups
      R1303.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1303.weights by decide +kernel]
        exact R1303.endpoints_ok) (sorted_of_strict _ R1303.strict)

theorem V2K14GroupRows162_covered : ∀ r ∈ V2K14MovingAffine10.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1296
  · exact row1297
  · exact row1298
  · exact row1299
  · exact row1300
  · exact row1301
  · exact row1302
  · exact row1303

end DistinctCycleLengths.V2K14Moving.GroupChecks
