module
public import DistinctCycleLengths.V2K14MovingAffine09
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1168
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1169
public import DistinctCycleLengths.V2K14GroupEvidence1170
public import DistinctCycleLengths.V2K14Shape26
public import DistinctCycleLengths.V2K14GroupEvidence1171
public import DistinctCycleLengths.V2K14GroupEvidence1172
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence1173
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1174
public import DistinctCycleLengths.V2K14GroupEvidence1175

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1168 : RowHistogram (V2K14MovingAffine09.part2[0]) := by
  let r := V2K14MovingAffine09.part2[0]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1168.groups R1168.strict
  · rw [show r.sourceIndex = 1199 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1168.tape R1168.word (explicit_masks _) R1168.groups
      R1168.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1168.weights by decide +kernel]
        exact R1168.endpoints_ok) (sorted_of_strict _ R1168.strict)

theorem row1169 : RowHistogram (V2K14MovingAffine09.part2[1]) := by
  let r := V2K14MovingAffine09.part2[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1169.groups R1169.strict
  · rw [show r.sourceIndex = 1200 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1169.tape R1169.word (explicit_masks _) R1169.groups
      R1169.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1169.weights by decide +kernel]
        exact R1169.endpoints_ok) (sorted_of_strict _ R1169.strict)

theorem row1170 : RowHistogram (V2K14MovingAffine09.part2[2]) := by
  let r := V2K14MovingAffine09.part2[2]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1170.groups R1170.strict
  · rw [show r.sourceIndex = 1201 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1170.tape R1170.word (explicit_masks _) R1170.groups
      R1170.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1170.weights by decide +kernel]
        exact R1170.endpoints_ok) (sorted_of_strict _ R1170.strict)

theorem row1171 : RowHistogram (V2K14MovingAffine09.part2[3]) := by
  let r := V2K14MovingAffine09.part2[3]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1171.groups R1171.strict
  · rw [show r.sourceIndex = 1202 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1171.tape R1171.word (explicit_masks _) R1171.groups
      R1171.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1171.weights by decide +kernel]
        exact R1171.endpoints_ok) (sorted_of_strict _ R1171.strict)

theorem row1172 : RowHistogram (V2K14MovingAffine09.part2[4]) := by
  let r := V2K14MovingAffine09.part2[4]
  let s := Spectra.shape124
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1172.groups R1172.strict
  · rw [show r.sourceIndex = 1203 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1172.tape R1172.word (explicit_masks _) R1172.groups
      R1172.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1172.weights by decide +kernel]
        exact R1172.endpoints_ok) (sorted_of_strict _ R1172.strict)

theorem row1173 : RowHistogram (V2K14MovingAffine09.part2[5]) := by
  let r := V2K14MovingAffine09.part2[5]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1173.groups R1173.strict
  · rw [show r.sourceIndex = 1204 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1173.tape R1173.word (explicit_masks _) R1173.groups
      R1173.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1173.weights by decide +kernel]
        exact R1173.endpoints_ok) (sorted_of_strict _ R1173.strict)

theorem row1174 : RowHistogram (V2K14MovingAffine09.part2[6]) := by
  let r := V2K14MovingAffine09.part2[6]
  let s := Spectra.shape105
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1174.groups R1174.strict
  · rw [show r.sourceIndex = 1205 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 26 R1174.tape R1174.word (explicit_masks _) R1174.groups
      R1174.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1174.weights by decide +kernel]
        exact R1174.endpoints_ok) (sorted_of_strict _ R1174.strict)

theorem row1175 : RowHistogram (V2K14MovingAffine09.part2[7]) := by
  let r := V2K14MovingAffine09.part2[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1175.groups R1175.strict
  · rw [show r.sourceIndex = 1206 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1175.tape R1175.word (explicit_masks _) R1175.groups
      R1175.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1175.weights by decide +kernel]
        exact R1175.endpoints_ok) (sorted_of_strict _ R1175.strict)

theorem V2K14GroupRows146_covered : ∀ r ∈ V2K14MovingAffine09.part2, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1168
  · exact row1169
  · exact row1170
  · exact row1171
  · exact row1172
  · exact row1173
  · exact row1174
  · exact row1175

end DistinctCycleLengths.V2K14Moving.GroupChecks
