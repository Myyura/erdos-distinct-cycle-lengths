module
public import DistinctCycleLengths.V2K14MovingAffine01
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0136
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence0137
public import DistinctCycleLengths.V2K14Shape22
public import DistinctCycleLengths.V2K14GroupEvidence0138
public import DistinctCycleLengths.V2K14GroupEvidence0139
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0140
public import DistinctCycleLengths.V2K14GroupEvidence0141
public import DistinctCycleLengths.V2K14GroupEvidence0142
public import DistinctCycleLengths.V2K14GroupEvidence0143

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row136 : RowHistogram (V2K14MovingAffine01.part1[0]) := by
  let r := V2K14MovingAffine01.part1[0]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R136.groups R136.strict
  · rw [show r.sourceIndex = 167 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R136.tape R136.word (explicit_masks _) R136.groups
      R136.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R136.weights by decide +kernel]
        exact R136.endpoints_ok) (sorted_of_strict _ R136.strict)

theorem row137 : RowHistogram (V2K14MovingAffine01.part1[1]) := by
  let r := V2K14MovingAffine01.part1[1]
  let s := Spectra.shape90
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R137.groups R137.strict
  · rw [show r.sourceIndex = 168 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R137.tape R137.word (explicit_masks _) R137.groups
      R137.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R137.weights by decide +kernel]
        exact R137.endpoints_ok) (sorted_of_strict _ R137.strict)

theorem row138 : RowHistogram (V2K14MovingAffine01.part1[2]) := by
  let r := V2K14MovingAffine01.part1[2]
  let s := Spectra.shape90
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R138.groups R138.strict
  · rw [show r.sourceIndex = 169 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R138.tape R138.word (explicit_masks _) R138.groups
      R138.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R138.weights by decide +kernel]
        exact R138.endpoints_ok) (sorted_of_strict _ R138.strict)

theorem row139 : RowHistogram (V2K14MovingAffine01.part1[3]) := by
  let r := V2K14MovingAffine01.part1[3]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R139.groups R139.strict
  · rw [show r.sourceIndex = 170 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R139.tape R139.word (explicit_masks _) R139.groups
      R139.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R139.weights by decide +kernel]
        exact R139.endpoints_ok) (sorted_of_strict _ R139.strict)

theorem row140 : RowHistogram (V2K14MovingAffine01.part1[4]) := by
  let r := V2K14MovingAffine01.part1[4]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R140.groups R140.strict
  · rw [show r.sourceIndex = 171 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R140.tape R140.word (explicit_masks _) R140.groups
      R140.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R140.weights by decide +kernel]
        exact R140.endpoints_ok) (sorted_of_strict _ R140.strict)

theorem row141 : RowHistogram (V2K14MovingAffine01.part1[5]) := by
  let r := V2K14MovingAffine01.part1[5]
  let s := Spectra.shape90
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R141.groups R141.strict
  · rw [show r.sourceIndex = 172 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R141.tape R141.word (explicit_masks _) R141.groups
      R141.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R141.weights by decide +kernel]
        exact R141.endpoints_ok) (sorted_of_strict _ R141.strict)

theorem row142 : RowHistogram (V2K14MovingAffine01.part1[6]) := by
  let r := V2K14MovingAffine01.part1[6]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R142.groups R142.strict
  · rw [show r.sourceIndex = 173 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R142.tape R142.word (explicit_masks _) R142.groups
      R142.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R142.weights by decide +kernel]
        exact R142.endpoints_ok) (sorted_of_strict _ R142.strict)

theorem row143 : RowHistogram (V2K14MovingAffine01.part1[7]) := by
  let r := V2K14MovingAffine01.part1[7]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R143.groups R143.strict
  · rw [show r.sourceIndex = 174 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R143.tape R143.word (explicit_masks _) R143.groups
      R143.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R143.weights by decide +kernel]
        exact R143.endpoints_ok) (sorted_of_strict _ R143.strict)

theorem V2K14GroupRows017_covered : ∀ r ∈ V2K14MovingAffine01.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row136
  · exact row137
  · exact row138
  · exact row139
  · exact row140
  · exact row141
  · exact row142
  · exact row143

end DistinctCycleLengths.V2K14Moving.GroupChecks
