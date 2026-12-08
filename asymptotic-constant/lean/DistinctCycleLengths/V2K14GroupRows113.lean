module
public import DistinctCycleLengths.V2K14MovingAffine07
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0904
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0905
public import DistinctCycleLengths.V2K14Shape31
public import DistinctCycleLengths.V2K14GroupEvidence0906
public import DistinctCycleLengths.V2K14GroupEvidence0907
public import DistinctCycleLengths.V2K14Shape12
public import DistinctCycleLengths.V2K14GroupEvidence0908
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0909
public import DistinctCycleLengths.V2K14GroupEvidence0910
public import DistinctCycleLengths.V2K14GroupEvidence0911

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row904 : RowHistogram (V2K14MovingAffine07.part1[0]) := by
  let r := V2K14MovingAffine07.part1[0]
  let s := Spectra.shape3
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R904.groups R904.strict
  · rw [show r.sourceIndex = 935 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R904.tape R904.word (explicit_masks _) R904.groups
      R904.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R904.weights by decide +kernel]
        exact R904.endpoints_ok) (sorted_of_strict _ R904.strict)

theorem row905 : RowHistogram (V2K14MovingAffine07.part1[1]) := by
  let r := V2K14MovingAffine07.part1[1]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R905.groups R905.strict
  · rw [show r.sourceIndex = 936 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R905.tape R905.word (explicit_masks _) R905.groups
      R905.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R905.weights by decide +kernel]
        exact R905.endpoints_ok) (sorted_of_strict _ R905.strict)

theorem row906 : RowHistogram (V2K14MovingAffine07.part1[2]) := by
  let r := V2K14MovingAffine07.part1[2]
  let s := Spectra.shape127
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R906.groups R906.strict
  · rw [show r.sourceIndex = 937 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 52 R906.tape R906.word (explicit_masks _) R906.groups
      R906.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R906.weights by decide +kernel]
        exact R906.endpoints_ok) (sorted_of_strict _ R906.strict)

theorem row907 : RowHistogram (V2K14MovingAffine07.part1[3]) := by
  let r := V2K14MovingAffine07.part1[3]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R907.groups R907.strict
  · rw [show r.sourceIndex = 938 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R907.tape R907.word (explicit_masks _) R907.groups
      R907.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R907.weights by decide +kernel]
        exact R907.endpoints_ok) (sorted_of_strict _ R907.strict)

theorem row908 : RowHistogram (V2K14MovingAffine07.part1[4]) := by
  let r := V2K14MovingAffine07.part1[4]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R908.groups R908.strict
  · rw [show r.sourceIndex = 939 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R908.tape R908.word (explicit_masks _) R908.groups
      R908.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R908.weights by decide +kernel]
        exact R908.endpoints_ok) (sorted_of_strict _ R908.strict)

theorem row909 : RowHistogram (V2K14MovingAffine07.part1[5]) := by
  let r := V2K14MovingAffine07.part1[5]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R909.groups R909.strict
  · rw [show r.sourceIndex = 940 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R909.tape R909.word (explicit_masks _) R909.groups
      R909.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R909.weights by decide +kernel]
        exact R909.endpoints_ok) (sorted_of_strict _ R909.strict)

theorem row910 : RowHistogram (V2K14MovingAffine07.part1[6]) := by
  let r := V2K14MovingAffine07.part1[6]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R910.groups R910.strict
  · rw [show r.sourceIndex = 941 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R910.tape R910.word (explicit_masks _) R910.groups
      R910.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R910.weights by decide +kernel]
        exact R910.endpoints_ok) (sorted_of_strict _ R910.strict)

theorem row911 : RowHistogram (V2K14MovingAffine07.part1[7]) := by
  let r := V2K14MovingAffine07.part1[7]
  let s := Spectra.shape51
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R911.groups R911.strict
  · rw [show r.sourceIndex = 942 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R911.tape R911.word (explicit_masks _) R911.groups
      R911.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R911.weights by decide +kernel]
        exact R911.endpoints_ok) (sorted_of_strict _ R911.strict)

theorem V2K14GroupRows113_covered : ∀ r ∈ V2K14MovingAffine07.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row904
  · exact row905
  · exact row906
  · exact row907
  · exact row908
  · exact row909
  · exact row910
  · exact row911

end DistinctCycleLengths.V2K14Moving.GroupChecks
