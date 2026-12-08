module
public import DistinctCycleLengths.V2K14MovingAffine08
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1144
public import DistinctCycleLengths.V2K14Shape06
public import DistinctCycleLengths.V2K14GroupEvidence1145
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence1146
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence1147
public import DistinctCycleLengths.V2K14GroupEvidence1148
public import DistinctCycleLengths.V2K14Shape03
public import DistinctCycleLengths.V2K14GroupEvidence1149
public import DistinctCycleLengths.V2K14Shape11
public import DistinctCycleLengths.V2K14GroupEvidence1150
public import DistinctCycleLengths.V2K14Shape19
public import DistinctCycleLengths.V2K14GroupEvidence1151

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1144 : RowHistogram (V2K14MovingAffine08.part15[0]) := by
  let r := V2K14MovingAffine08.part15[0]
  let s := Spectra.shape26
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1144.groups R1144.strict
  · rw [show r.sourceIndex = 1175 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1144.tape R1144.word (explicit_masks _) R1144.groups
      R1144.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1144.weights by decide +kernel]
        exact R1144.endpoints_ok) (sorted_of_strict _ R1144.strict)

theorem row1145 : RowHistogram (V2K14MovingAffine08.part15[1]) := by
  let r := V2K14MovingAffine08.part15[1]
  let s := Spectra.shape157
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1145.groups R1145.strict
  · rw [show r.sourceIndex = 1176 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R1145.tape R1145.word (explicit_masks _) R1145.groups
      R1145.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1145.weights by decide +kernel]
        exact R1145.endpoints_ok) (sorted_of_strict _ R1145.strict)

theorem row1146 : RowHistogram (V2K14MovingAffine08.part15[2]) := by
  let r := V2K14MovingAffine08.part15[2]
  let s := Spectra.shape124
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1146.groups R1146.strict
  · rw [show r.sourceIndex = 1177 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1146.tape R1146.word (explicit_masks _) R1146.groups
      R1146.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1146.weights by decide +kernel]
        exact R1146.endpoints_ok) (sorted_of_strict _ R1146.strict)

theorem row1147 : RowHistogram (V2K14MovingAffine08.part15[3]) := by
  let r := V2K14MovingAffine08.part15[3]
  let s := Spectra.shape159
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1147.groups R1147.strict
  · rw [show r.sourceIndex = 1178 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 47 R1147.tape R1147.word (explicit_masks _) R1147.groups
      R1147.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1147.weights by decide +kernel]
        exact R1147.endpoints_ok) (sorted_of_strict _ R1147.strict)

theorem row1148 : RowHistogram (V2K14MovingAffine08.part15[4]) := by
  let r := V2K14MovingAffine08.part15[4]
  let s := Spectra.shape15
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1148.groups R1148.strict
  · rw [show r.sourceIndex = 1179 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 14 R1148.tape R1148.word (explicit_masks _) R1148.groups
      R1148.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1148.weights by decide +kernel]
        exact R1148.endpoints_ok) (sorted_of_strict _ R1148.strict)

theorem row1149 : RowHistogram (V2K14MovingAffine08.part15[5]) := by
  let r := V2K14MovingAffine08.part15[5]
  let s := Spectra.shape47
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1149.groups R1149.strict
  · rw [show r.sourceIndex = 1180 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1149.tape R1149.word (explicit_masks _) R1149.groups
      R1149.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1149.weights by decide +kernel]
        exact R1149.endpoints_ok) (sorted_of_strict _ R1149.strict)

theorem row1150 : RowHistogram (V2K14MovingAffine08.part15[6]) := by
  let r := V2K14MovingAffine08.part15[6]
  let s := Spectra.shape76
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1150.groups R1150.strict
  · rw [show r.sourceIndex = 1181 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1150.tape R1150.word (explicit_masks _) R1150.groups
      R1150.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1150.weights by decide +kernel]
        exact R1150.endpoints_ok) (sorted_of_strict _ R1150.strict)

theorem row1151 : RowHistogram (V2K14MovingAffine08.part15[7]) := by
  let r := V2K14MovingAffine08.part15[7]
  let s := Spectra.shape45
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1151.groups R1151.strict
  · rw [show r.sourceIndex = 1182 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1151.tape R1151.word (explicit_masks _) R1151.groups
      R1151.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1151.weights by decide +kernel]
        exact R1151.endpoints_ok) (sorted_of_strict _ R1151.strict)

theorem V2K14GroupRows143_covered : ∀ r ∈ V2K14MovingAffine08.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1144
  · exact row1145
  · exact row1146
  · exact row1147
  · exact row1148
  · exact row1149
  · exact row1150
  · exact row1151

end DistinctCycleLengths.V2K14Moving.GroupChecks
