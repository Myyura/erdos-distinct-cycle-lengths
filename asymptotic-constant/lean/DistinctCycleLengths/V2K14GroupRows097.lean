module
public import DistinctCycleLengths.V2K14MovingAffine06
public import DistinctCycleLengths.V2BandGroupRows
public import DistinctCycleLengths.V2K14GroupEvidence0776
public import DistinctCycleLengths.V2K14Shape28
public import DistinctCycleLengths.V2K14GroupEvidence0777
public import DistinctCycleLengths.V2K14Shape17
public import DistinctCycleLengths.V2K14GroupEvidence0778
public import DistinctCycleLengths.V2K14Shape00
public import DistinctCycleLengths.V2K14GroupEvidence0779
public import DistinctCycleLengths.V2K14Shape39
public import DistinctCycleLengths.V2K14GroupEvidence0780
public import DistinctCycleLengths.V2K14GroupEvidence0781
public import DistinctCycleLengths.V2K14GroupEvidence0782
public import DistinctCycleLengths.V2K14GroupEvidence0783
public import DistinctCycleLengths.V2K14Shape01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

open V2MaskGraph V2K14Fixed

theorem row776 : RowHistogram (V2K14MovingAffine06.part1[0]) := by
  let r := V2K14MovingAffine06.part1[0]
  let s := Spectra.shape115
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R776.groups R776.strict
  · rw [show r.sourceIndex = 807 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 57 R776.tape R776.word (explicit_masks _) R776.groups
      R776.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R776.weights by decide +kernel]
        exact R776.endpoints_ok) (sorted_of_strict _ R776.strict)

theorem row777 : RowHistogram (V2K14MovingAffine06.part1[1]) := by
  let r := V2K14MovingAffine06.part1[1]
  let s := Spectra.shape69
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R777.groups R777.strict
  · rw [show r.sourceIndex = 808 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 29 R777.tape R777.word (explicit_masks _) R777.groups
      R777.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R777.weights by decide +kernel]
        exact R777.endpoints_ok) (sorted_of_strict _ R777.strict)

theorem row778 : RowHistogram (V2K14MovingAffine06.part1[2]) := by
  let r := V2K14MovingAffine06.part1[2]
  let s := Spectra.shape0
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R778.groups R778.strict
  · rw [show r.sourceIndex = 809 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R778.tape R778.word (explicit_masks _) R778.groups
      R778.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R778.weights by decide +kernel]
        exact R778.endpoints_ok) (sorted_of_strict _ R778.strict)

theorem row779 : RowHistogram (V2K14MovingAffine06.part1[3]) := by
  let r := V2K14MovingAffine06.part1[3]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R779.groups R779.strict
  · rw [show r.sourceIndex = 810 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R779.tape R779.word (explicit_masks _) R779.groups
      R779.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R779.weights by decide +kernel]
        exact R779.endpoints_ok) (sorted_of_strict _ R779.strict)

theorem row780 : RowHistogram (V2K14MovingAffine06.part1[4]) := by
  let r := V2K14MovingAffine06.part1[4]
  let s := Spectra.shape156
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R780.groups R780.strict
  · rw [show r.sourceIndex = 811 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 54 R780.tape R780.word (explicit_masks _) R780.groups
      R780.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R780.weights by decide +kernel]
        exact R780.endpoints_ok) (sorted_of_strict _ R780.strict)

theorem row781 : RowHistogram (V2K14MovingAffine06.part1[5]) := by
  let r := V2K14MovingAffine06.part1[5]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R781.groups R781.strict
  · rw [show r.sourceIndex = 812 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R781.tape R781.word (explicit_masks _) R781.groups
      R781.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R781.weights by decide +kernel]
        exact R781.endpoints_ok) (sorted_of_strict _ R781.strict)

theorem row782 : RowHistogram (V2K14MovingAffine06.part1[6]) := by
  let r := V2K14MovingAffine06.part1[6]
  let s := Spectra.shape1
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R782.groups R782.strict
  · rw [show r.sourceIndex = 813 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R782.tape R782.word (explicit_masks _) R782.groups
      R782.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R782.weights by decide +kernel]
        exact R782.endpoints_ok) (sorted_of_strict _ R782.strict)

theorem row783 : RowHistogram (V2K14MovingAffine06.part1[7]) := by
  let r := V2K14MovingAffine06.part1[7]
  let s := Spectra.shape5
  apply row_histogram r s (by decide +kernel) (by decide +kernel) (by decide +kernel) R783.groups R783.strict
  · rw [show r.sourceIndex = 814 by decide +kernel]
    decide +kernel
  · exact physical_grouped r s.data.masks 7 R783.tape R783.word (explicit_masks _) R783.groups
      R783.marked (by
        rw [show 320/r.edgeDen = 1 by decide +kernel, show r.weights = R783.weights by decide +kernel]
        exact R783.endpoints_ok) (sorted_of_strict _ R783.strict)

theorem V2K14GroupRows097_covered : ∀ r ∈ V2K14MovingAffine06.part1, RowHistogram r := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have bound : i < 8 := hi
  interval_cases i
  · exact row776
  · exact row777
  · exact row778
  · exact row779
  · exact row780
  · exact row781
  · exact row782
  · exact row783

end DistinctCycleLengths.V2K14Moving.GroupChecks
