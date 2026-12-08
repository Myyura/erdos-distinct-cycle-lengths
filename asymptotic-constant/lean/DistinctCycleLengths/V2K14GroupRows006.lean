module
public import DistinctCycleLengths.V2K14MovingAffine00
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0048
public import DistinctCycleLengths.V2K14Shape25
public import DistinctCycleLengths.V2K14GroupEvidence0049
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0050
public import DistinctCycleLengths.V2K14Shape20
public import DistinctCycleLengths.V2K14GroupEvidence0051
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0052
public import DistinctCycleLengths.V2K14GroupEvidence0053
public import DistinctCycleLengths.V2K14GroupEvidence0054
public import DistinctCycleLengths.V2K14GroupEvidence0055

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row48 : RowHistogram (V2K14MovingAffine00.part6[0]) := by
  let r := V2K14MovingAffine00.part6[0]
  let s := Spectra.shape101
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R48.groups R48.strict
  · rw [show r.sourceIndex = 56 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R48.tape R48.word (explicit_masks _) R48.groups
      R48.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R48.weights by decide +kernel]
        exact R48.endpoints_ok) (sorted_of_strict _ R48.strict)

theorem row49 : RowHistogram (V2K14MovingAffine00.part6[1]) := by
  let r := V2K14MovingAffine00.part6[1]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R49.groups R49.strict
  · rw [show r.sourceIndex = 57 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R49.tape R49.word (explicit_masks _) R49.groups
      R49.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R49.weights by decide +kernel]
        exact R49.endpoints_ok) (sorted_of_strict _ R49.strict)

theorem row50 : RowHistogram (V2K14MovingAffine00.part6[2]) := by
  let r := V2K14MovingAffine00.part6[2]
  let s := Spectra.shape82
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R50.groups R50.strict
  · rw [show r.sourceIndex = 58 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 28 R50.tape R50.word (explicit_masks _) R50.groups
      R50.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R50.weights by decide +kernel]
        exact R50.endpoints_ok) (sorted_of_strict _ R50.strict)

theorem row51 : RowHistogram (V2K14MovingAffine00.part6[3]) := by
  let r := V2K14MovingAffine00.part6[3]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R51.groups R51.strict
  · rw [show r.sourceIndex = 66 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R51.tape R51.word (explicit_masks _) R51.groups
      R51.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R51.weights by decide +kernel]
        exact R51.endpoints_ok) (sorted_of_strict _ R51.strict)

theorem row52 : RowHistogram (V2K14MovingAffine00.part6[4]) := by
  let r := V2K14MovingAffine00.part6[4]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R52.groups R52.strict
  · rw [show r.sourceIndex = 67 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R52.tape R52.word (explicit_masks _) R52.groups
      R52.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R52.weights by decide +kernel]
        exact R52.endpoints_ok) (sorted_of_strict _ R52.strict)

theorem row53 : RowHistogram (V2K14MovingAffine00.part6[5]) := by
  let r := V2K14MovingAffine00.part6[5]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R53.groups R53.strict
  · rw [show r.sourceIndex = 68 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R53.tape R53.word (explicit_masks _) R53.groups
      R53.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R53.weights by decide +kernel]
        exact R53.endpoints_ok) (sorted_of_strict _ R53.strict)

theorem row54 : RowHistogram (V2K14MovingAffine00.part6[6]) := by
  let r := V2K14MovingAffine00.part6[6]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R54.groups R54.strict
  · rw [show r.sourceIndex = 69 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R54.tape R54.word (explicit_masks _) R54.groups
      R54.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R54.weights by decide +kernel]
        exact R54.endpoints_ok) (sorted_of_strict _ R54.strict)

theorem row55 : RowHistogram (V2K14MovingAffine00.part6[7]) := by
  let r := V2K14MovingAffine00.part6[7]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R55.groups R55.strict
  · rw [show r.sourceIndex = 70 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R55.tape R55.word (explicit_masks _) R55.groups
      R55.marked (by
        rw [show 320/r.edgeDen = 2 by decide +kernel, show r.weights = R55.weights by decide +kernel]
        exact R55.endpoints_ok) (sorted_of_strict _ R55.strict)

theorem V2K14GroupRows006_covered : ∀ r ∈ V2K14MovingAffine00.part6, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55

end DistinctCycleLengths.V2K14Moving.GroupChecks
