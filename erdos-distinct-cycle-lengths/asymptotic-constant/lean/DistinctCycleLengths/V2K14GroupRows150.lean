module
public import DistinctCycleLengths.V2K14MovingAffine09
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1200
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1201
public import DistinctCycleLengths.V2K14GroupEvidence1202
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence1203
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence1204
public import DistinctCycleLengths.V2K14GroupEvidence1205
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1206
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1207

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1200 : RowHistogram (V2K14MovingAffine09.part6[0]) := by
  let r := V2K14MovingAffine09.part6[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1200.groups R1200.strict
  · rw [show r.sourceIndex = 1231 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1200.tape R1200.word (explicit_masks _) R1200.groups
      R1200.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1200.weights by decide +kernel]
        exact R1200.endpoints_ok) (sorted_of_strict _ R1200.strict)

theorem row1201 : RowHistogram (V2K14MovingAffine09.part6[1]) := by
  let r := V2K14MovingAffine09.part6[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1201.groups R1201.strict
  · rw [show r.sourceIndex = 1232 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1201.tape R1201.word (explicit_masks _) R1201.groups
      R1201.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1201.weights by decide +kernel]
        exact R1201.endpoints_ok) (sorted_of_strict _ R1201.strict)

theorem row1202 : RowHistogram (V2K14MovingAffine09.part6[2]) := by
  let r := V2K14MovingAffine09.part6[2]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1202.groups R1202.strict
  · rw [show r.sourceIndex = 1233 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1202.tape R1202.word (explicit_masks _) R1202.groups
      R1202.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1202.weights by decide +kernel]
        exact R1202.endpoints_ok) (sorted_of_strict _ R1202.strict)

theorem row1203 : RowHistogram (V2K14MovingAffine09.part6[3]) := by
  let r := V2K14MovingAffine09.part6[3]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1203.groups R1203.strict
  · rw [show r.sourceIndex = 1234 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1203.tape R1203.word (explicit_masks _) R1203.groups
      R1203.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1203.weights by decide +kernel]
        exact R1203.endpoints_ok) (sorted_of_strict _ R1203.strict)

theorem row1204 : RowHistogram (V2K14MovingAffine09.part6[4]) := by
  let r := V2K14MovingAffine09.part6[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1204.groups R1204.strict
  · rw [show r.sourceIndex = 1235 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1204.tape R1204.word (explicit_masks _) R1204.groups
      R1204.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1204.weights by decide +kernel]
        exact R1204.endpoints_ok) (sorted_of_strict _ R1204.strict)

theorem row1205 : RowHistogram (V2K14MovingAffine09.part6[5]) := by
  let r := V2K14MovingAffine09.part6[5]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1205.groups R1205.strict
  · rw [show r.sourceIndex = 1236 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1205.tape R1205.word (explicit_masks _) R1205.groups
      R1205.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1205.weights by decide +kernel]
        exact R1205.endpoints_ok) (sorted_of_strict _ R1205.strict)

theorem row1206 : RowHistogram (V2K14MovingAffine09.part6[6]) := by
  let r := V2K14MovingAffine09.part6[6]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1206.groups R1206.strict
  · rw [show r.sourceIndex = 1237 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1206.tape R1206.word (explicit_masks _) R1206.groups
      R1206.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1206.weights by decide +kernel]
        exact R1206.endpoints_ok) (sorted_of_strict _ R1206.strict)

theorem row1207 : RowHistogram (V2K14MovingAffine09.part6[7]) := by
  let r := V2K14MovingAffine09.part6[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1207.groups R1207.strict
  · rw [show r.sourceIndex = 1238 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1207.tape R1207.word (explicit_masks _) R1207.groups
      R1207.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1207.weights by decide +kernel]
        exact R1207.endpoints_ok) (sorted_of_strict _ R1207.strict)

theorem V2K14GroupRows150_covered : ∀ r ∈ V2K14MovingAffine09.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1200
  · exact row1201
  · exact row1202
  · exact row1203
  · exact row1204
  · exact row1205
  · exact row1206
  · exact row1207

end DistinctCycleLengths.V2K14Moving.GroupChecks
