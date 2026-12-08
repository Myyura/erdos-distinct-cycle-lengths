module
public import DistinctCycleLengths.V2K14MovingAffine07
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence1016
public import DistinctCycleLengths.V2K14Shape29
public import DistinctCycleLengths.V2K14GroupEvidence1017
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence1018
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence1019
public import DistinctCycleLengths.V2K14GroupEvidence1020
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence1021
public import DistinctCycleLengths.V2K14GroupEvidence1022
public import DistinctCycleLengths.V2K14Shape33
public import DistinctCycleLengths.V2K14GroupEvidence1023
public import DistinctCycleLengths.V2K14Shape00

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row1016 : RowHistogram (V2K14MovingAffine07.part15[0]) := by
  let r := V2K14MovingAffine07.part15[0]
  let s := Spectra.shape119
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1016.groups R1016.strict
  · rw [show r.sourceIndex = 1047 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1016.tape R1016.word (explicit_masks _) R1016.groups
      R1016.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1016.weights by decide +kernel]
        exact R1016.endpoints_ok) (sorted_of_strict _ R1016.strict)

theorem row1017 : RowHistogram (V2K14MovingAffine07.part15[1]) := by
  let r := V2K14MovingAffine07.part15[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1017.groups R1017.strict
  · rw [show r.sourceIndex = 1048 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R1017.tape R1017.word (explicit_masks _) R1017.groups
      R1017.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1017.weights by decide +kernel]
        exact R1017.endpoints_ok) (sorted_of_strict _ R1017.strict)

theorem row1018 : RowHistogram (V2K14MovingAffine07.part15[2]) := by
  let r := V2K14MovingAffine07.part15[2]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1018.groups R1018.strict
  · rw [show r.sourceIndex = 1049 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1018.tape R1018.word (explicit_masks _) R1018.groups
      R1018.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1018.weights by decide +kernel]
        exact R1018.endpoints_ok) (sorted_of_strict _ R1018.strict)

theorem row1019 : RowHistogram (V2K14MovingAffine07.part15[3]) := by
  let r := V2K14MovingAffine07.part15[3]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1019.groups R1019.strict
  · rw [show r.sourceIndex = 1050 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1019.tape R1019.word (explicit_masks _) R1019.groups
      R1019.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1019.weights by decide +kernel]
        exact R1019.endpoints_ok) (sorted_of_strict _ R1019.strict)

theorem row1020 : RowHistogram (V2K14MovingAffine07.part15[4]) := by
  let r := V2K14MovingAffine07.part15[4]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1020.groups R1020.strict
  · rw [show r.sourceIndex = 1051 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R1020.tape R1020.word (explicit_masks _) R1020.groups
      R1020.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1020.weights by decide +kernel]
        exact R1020.endpoints_ok) (sorted_of_strict _ R1020.strict)

theorem row1021 : RowHistogram (V2K14MovingAffine07.part15[5]) := by
  let r := V2K14MovingAffine07.part15[5]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1021.groups R1021.strict
  · rw [show r.sourceIndex = 1052 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R1021.tape R1021.word (explicit_masks _) R1021.groups
      R1021.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1021.weights by decide +kernel]
        exact R1021.endpoints_ok) (sorted_of_strict _ R1021.strict)

theorem row1022 : RowHistogram (V2K14MovingAffine07.part15[6]) := by
  let r := V2K14MovingAffine07.part15[6]
  let s := Spectra.shape133
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1022.groups R1022.strict
  · rw [show r.sourceIndex = 1053 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R1022.tape R1022.word (explicit_masks _) R1022.groups
      R1022.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1022.weights by decide +kernel]
        exact R1022.endpoints_ok) (sorted_of_strict _ R1022.strict)

theorem row1023 : RowHistogram (V2K14MovingAffine07.part15[7]) := by
  let r := V2K14MovingAffine07.part15[7]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R1023.groups R1023.strict
  · rw [show r.sourceIndex = 1054 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R1023.tape R1023.word (explicit_masks _) R1023.groups
      R1023.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R1023.weights by decide +kernel]
        exact R1023.endpoints_ok) (sorted_of_strict _ R1023.strict)

theorem V2K14GroupRows127_covered : ∀ r ∈ V2K14MovingAffine07.part15, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row1016
  · exact row1017
  · exact row1018
  · exact row1019
  · exact row1020
  · exact row1021
  · exact row1022
  · exact row1023

end DistinctCycleLengths.V2K14Moving.GroupChecks
