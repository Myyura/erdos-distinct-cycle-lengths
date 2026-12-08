module
public import DistinctCycleLengths.V2K14MovingAffine09
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1160
public import DistinctCycleLengths.V2K14Shape03
public import DistinctCycleLengths.V2K14GroupEvidence1161
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence1162
public import DistinctCycleLengths.V2K14GroupEvidence1163
public import DistinctCycleLengths.V2K14GroupEvidence1164
public import DistinctCycleLengths.V2K14Shape04
public import DistinctCycleLengths.V2K14GroupEvidence1165
public import DistinctCycleLengths.V2K14GroupEvidence1166
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence1167

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1160 : RowHistogram (V2K14MovingAffine09.part1[0]) := by
  let r := V2K14MovingAffine09.part1[0]
  let s := Spectra.shape15
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1160.groups R1160.strict
  · rw [show r.sourceIndex = 1191 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1160.tape R1160.word (explicit_masks _) R1160.groups
      R1160.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1160.weights by decide +kernel]
        exact R1160.endpoints_ok) (sorted_of_strict _ R1160.strict)

theorem row1161 : RowHistogram (V2K14MovingAffine09.part1[1]) := by
  let r := V2K14MovingAffine09.part1[1]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1161.groups R1161.strict
  · rw [show r.sourceIndex = 1192 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1161.tape R1161.word (explicit_masks _) R1161.groups
      R1161.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1161.weights by decide +kernel]
        exact R1161.endpoints_ok) (sorted_of_strict _ R1161.strict)

theorem row1162 : RowHistogram (V2K14MovingAffine09.part1[2]) := by
  let r := V2K14MovingAffine09.part1[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1162.groups R1162.strict
  · rw [show r.sourceIndex = 1193 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1162.tape R1162.word (explicit_masks _) R1162.groups
      R1162.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1162.weights by decide +kernel]
        exact R1162.endpoints_ok) (sorted_of_strict _ R1162.strict)

theorem row1163 : RowHistogram (V2K14MovingAffine09.part1[3]) := by
  let r := V2K14MovingAffine09.part1[3]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1163.groups R1163.strict
  · rw [show r.sourceIndex = 1194 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1163.tape R1163.word (explicit_masks _) R1163.groups
      R1163.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1163.weights by decide +kernel]
        exact R1163.endpoints_ok) (sorted_of_strict _ R1163.strict)

theorem row1164 : RowHistogram (V2K14MovingAffine09.part1[4]) := by
  let r := V2K14MovingAffine09.part1[4]
  let s := Spectra.shape17
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1164.groups R1164.strict
  · rw [show r.sourceIndex = 1195 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R1164.tape R1164.word (explicit_masks _) R1164.groups
      R1164.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1164.weights by decide +kernel]
        exact R1164.endpoints_ok) (sorted_of_strict _ R1164.strict)

theorem row1165 : RowHistogram (V2K14MovingAffine09.part1[5]) := by
  let r := V2K14MovingAffine09.part1[5]
  let s := Spectra.shape17
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1165.groups R1165.strict
  · rw [show r.sourceIndex = 1196 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 15 R1165.tape R1165.word (explicit_masks _) R1165.groups
      R1165.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1165.weights by decide +kernel]
        exact R1165.endpoints_ok) (sorted_of_strict _ R1165.strict)

theorem row1166 : RowHistogram (V2K14MovingAffine09.part1[6]) := by
  let r := V2K14MovingAffine09.part1[6]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1166.groups R1166.strict
  · rw [show r.sourceIndex = 1197 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1166.tape R1166.word (explicit_masks _) R1166.groups
      R1166.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1166.weights by decide +kernel]
        exact R1166.endpoints_ok) (sorted_of_strict _ R1166.strict)

theorem row1167 : RowHistogram (V2K14MovingAffine09.part1[7]) := by
  let r := V2K14MovingAffine09.part1[7]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1167.groups R1167.strict
  · rw [show r.sourceIndex = 1198 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R1167.tape R1167.word (explicit_masks _) R1167.groups
      R1167.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1167.weights by decide +kernel]
        exact R1167.endpoints_ok) (sorted_of_strict _ R1167.strict)

theorem V2K14GroupRows145_covered : ∀ r ∈ V2K14MovingAffine09.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1160
  · exact row1161
  · exact row1162
  · exact row1163
  · exact row1164
  · exact row1165
  · exact row1166
  · exact row1167

end DistinctCycleLengths.V2K14Moving.GroupChecks
